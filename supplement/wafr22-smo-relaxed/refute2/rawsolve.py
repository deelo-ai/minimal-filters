"""Independent (refuter #2) exact R1 minimiser over RAW nondeterministic filters (no Lemma S).
Filter F (deterministic, partial): n states, q0, d: dict (q,a)->q', col: list of frozensets.
F' raw: k vertices, initial set, edges E[u,a,v], vertex colour sets (nonempty).
R1 union semantics: for every s in L(F): V'(s) != empty and every u in V'(s) has c'(u) subset c(delta(s)).
CEGAR: SAT model -> exact BFS check over (q, V'(s)) -> counterexample string -> encode exactly."""
from pysat.solvers import Glucose4, Cadical153
SYMM = True

def check(F, k, I, E, cv):
    n, q0, d, col, L = F
    start = (q0, frozenset(I))
    par = {start: None}; frontier = [start]
    while frontier:
        nxt = []
        for st in frontier:
            q, S = st
            bad = (not S) or any(not (cv[u] <= col[q]) for u in S)
            if bad:
                w = []; cur = st
                while par[cur] is not None:
                    cur, a = par[cur]; w.append(a)
                return w[::-1]
            for a in L:
                if (q, a) in d:
                    S2 = frozenset(v for u in S for v in E.get((u, a), ()))
                    t = (d[(q, a)], S2)
                    if t not in par: par[t] = (st, a); nxt.append(t)
        frontier = nxt
    return None

def min_le_raw(F, k, maxit=20000):
    n, q0, d, col, L = F
    colours = sorted(set().union(*col), key=str)
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    Iv = [nv() for u in range(k)]
    Ev = {(u, a, v): nv() for u in range(k) for a in L for v in range(k)}
    Xv = [{c: nv() for c in colours} for u in range(k)]
    s = Cadical153()
    for u in range(k):
        s.add_clause([Xv[u][c] for c in colours])
        for i1 in range(len(colours)):
            for i2 in range(i1 + 1, len(colours)): s.add_clause([-Xv[u][colours[i1]], -Xv[u][colours[i2]]])
    # sound symmetry breaking: vertices sorted by (single) colour index (any F' can be permuted;
    # single colour per vertex is WLOG under union semantics: shrinking c'(u) keeps R1)
    if SYMM:
        for u in range(k - 1):
            for i1 in range(len(colours)):
                for i2 in range(i1):
                    s.add_clause([-Xv[u][colours[i1]], -Xv[u + 1][colours[i2]]])
    it = 0
    while True:
        if not s.solve(): return False, None, it
        m = set(l for l in s.get_model() if l > 0)
        I = [u for u in range(k) if Iv[u] in m]
        E = {}
        for (u, a, v), x in Ev.items():
            if x in m: E.setdefault((u, a), []).append(v)
        cv = [frozenset(c for c in colours if Xv[u][c] in m) for u in range(k)]
        w = check(F, k, I, E, cv)
        if w is None: return True, (I, E, cv), it
        it += 1
        if it > maxit: raise RuntimeError('maxit')
        # encode string w exactly
        q = q0; R = list(Iv)
        qs = [q]
        for a in w: q = d[(q, a)]; qs.append(q)
        def colcons(R, q):
            for u in range(k):
                for c in colours:
                    if c not in col[q]: s.add_clause([-R[u], -Xv[u][c]])
        colcons(R, qs[0])
        for t, a in enumerate(w):
            R2 = []
            for v in range(k):
                r = nv(); terms = []
                for u in range(k):
                    y = nv(); terms.append(y)
                    s.add_clause([-y, R[u]]); s.add_clause([-y, Ev[(u, a, v)]])
                    s.add_clause([y, -R[u], -Ev[(u, a, v)]])
                s.add_clause([-r] + terms)
                for y in terms: s.add_clause([r, -y])
                R2.append(r)
            R = R2
            colcons(R, qs[t + 1])
        s.add_clause(R)
