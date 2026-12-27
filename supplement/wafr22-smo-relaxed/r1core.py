"""Exact R1 nondeterministic minimisation of a deterministic filter (union semantics),
via Lemma S (saturated families) + CEGAR SAT.  From scratch for track semR1.

Filter F: states Q (ints), q0, delta: dict (q,a)->q', col: list of frozensets (nonempty).
R1: F' simulates F iff L(F) subset L(F') and for s in L(F): every vertex reached by s has
colours inside c(delta(s)).  Lemma S: min = least |family| of colour-consistent subsets U of Q
whose saturated NFA (U -a-> W iff empty != U.a subset W) survives on every s in L(F).
"""
import itertools
from pysat.solvers import Cadical153 as Solver
from pysat.card import CardEnc
SYM = True

class Filt:
    def __init__(s, n, q0, delta, col, letters):
        s.n, s.q0, s.delta, s.col, s.letters = n, q0, delta, col, list(letters)
        s.colours = sorted(set().union(*col), key=str)

def img(F, U, a):
    return frozenset(F.delta[(q, a)] for q in U if (q, a) in F.delta)

def survives(F, fam, sso=False):
    """Return None if saturated NFA of fam survives on all of L(F) (and, if sso, ... not used),
    else a counterexample string (list of letters) in L(F) whose run set is empty."""
    fam = [frozenset(U) for U in fam if U]
    init = frozenset(i for i, U in enumerate(fam) if F.q0 in U)
    start = (F.q0, init)
    if not init: return []
    seen = {start: None}; queue = [start]
    while queue:
        st = queue.pop(); q, S = st
        for a in F.letters:
            if (q, a) not in F.delta: continue
            q2 = F.delta[(q, a)]
            S2 = set()
            for i in S:
                Ia = img(F, fam[i], a)
                for j, W in enumerate(fam):
                    if Ia <= W: S2.add(j)
            S2 = frozenset(S2)
            nst = (q2, S2)
            if nst in seen: continue
            seen[nst] = (st, a)
            if not S2:
                w = [a]; cur = st
                while seen[cur] is not None:
                    cur, b = seen[cur]; w.append(b)
                return w[::-1]
            queue.append(nst)
    return None

def run_string(F, w):
    q = F.q0; out = [q]
    for a in w:
        q = F.delta[(q, a)]; out.append(q)
    return out

def min_le(F, k, maxit=5000, verbose=False):
    """Exact: is there a colour-consistent family of <= k subsets surviving on L(F)?"""
    n, C = F.n, F.colours
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    x = [[nv() for q in range(n)] for U in range(k)]
    cv = [{c: nv() for c in C} for U in range(k)]
    cls = []
    for U in range(k):
        cls.append([cv[U][c] for c in C])                       # some colour
        for q in range(n):
            for c in C:
                if c not in F.col[q]: cls.append([-x[U][q], -cv[U][c]])
    # symmetry breaking: q0 in member 0
    cls.append([x[0][F.q0]])
    # symmetry breaking (sound: any family can be sorted by minimum element, empties last)
    if SYM and F.q0 == 0:
        for U in range(k - 1):
            for q in range(n):
                cls.append([-x[U+1][q]] + [x[U][q2] for q2 in range(q + 1)])
    # saturated edge vars, created lazily per (U,a,W)
    E = {}
    def edge(U, a, W):
        key = (U, a, W)
        if key in E: return E[key]
        e = nv(); E[key] = e
        dom = [q for q in range(n) if (q, a) in F.delta]
        # e <-> (exists q in U with q.a defined) and (forall q in U: q.a defined -> delta in W)
        ne = nv()  # U.a nonempty
        cls.append([-ne] + [x[U][q] for q in dom])
        for q in dom: cls.append([ne, -x[U][q]])
        sub = []
        for q in dom:
            q2 = F.delta[(q, a)]
            # imp_q <-> (x[U][q] -> x[W][q2])
            sub.append((q, q2))
        cls.append([-e, ne])
        for (q, q2) in sub: cls.append([-e, -x[U][q], x[W][q2]])
        # reverse: ne and all implications -> e
        # e or not ne or OR_q (x[U][q] and not x[W][q2])  -> introduce viol vars
        vs = []
        for (q, q2) in sub:
            v = nv(); vs.append(v)
            cls.append([-v, x[U][q]]); cls.append([-v, -x[W][q2]])
            cls.append([v, -x[U][q], x[W][q2]])
        cls.append([e, -ne] + vs)
        return e
    sol = Solver(bootstrap_with=cls)
    added = 0
    def add_string(w):
        # P[t][U] <-> U in V_N(prefix_t); require some P[len][U]
        P = [x[U][F.q0] for U in range(k)]
        newcls = []
        for a in w:
            P2 = []
            for W in range(k):
                p = nv(); terms = []
                for U in range(k):
                    e = edge(U, a, W)
                    t_ = nv()
                    newcls += [[-t_, P[U]], [-t_, e], [t_, -P[U], -e]]
                    terms.append(t_)
                newcls += [[-p] + terms] + [[p, -t_] for t_ in terms]
                P2.append(p)
            P = P2
        newcls.append(P)
        return newcls
    it = 0
    pending_from = 0
    while True:
        # flush clauses created by edge()
        while pending_from < len(cls):
            sol.add_clause(cls[pending_from]); pending_from += 1
        if not sol.solve():
            return False, None, it
        m = set(l for l in sol.get_model() if l > 0)
        fam = [frozenset(q for q in range(n) if x[U][q] in m) for U in range(k)]
        cex = survives(F, fam)
        if cex is None:
            return True, fam, it
        it += 1
        if it > maxit: raise RuntimeError('too many iterations')
        nc = add_string(cex)
        while pending_from < len(cls):
            sol.add_clause(cls[pending_from]); pending_from += 1
        for c in nc: sol.add_clause(c)
        if verbose: print('cex', cex)
