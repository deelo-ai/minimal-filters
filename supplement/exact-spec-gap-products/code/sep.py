"""Exact minimum separating DFA for finite labelled samples (from scratch).

sample: dict word(tuple of ints) -> bool (True = must accept, False = must reject).
min_sep(sample) = least number of states of a complete DFA D with
  w in L(D) for label True, w notin L(D) for label False.
(For finite samples completeness is free: unused transitions can point anywhere.)

Encoding: APTA (prefix tree) colouring with transition variables.
Symmetry breaking: a greedy clique of pairwise-distinguishable APTA nodes gets fixed colours.
"""
import itertools, sys
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType


def apta(sample):
    nodes = {(): 0}
    order = [()]
    lab = {}
    for w, b in sample.items():
        for i in range(1, len(w) + 1):
            p = w[:i]
            if p not in nodes:
                nodes[p] = len(order); order.append(p)
        lab[nodes[w]] = b
    children = [dict() for _ in order]
    for p, i in nodes.items():
        if p:
            children[nodes[p[:-1]]][p[-1]] = i
    return order, children, lab


def distinguishable_pairs(order, children, lab):
    """dist(u,v) iff exists suffix z with uz,vz both labelled, different labels."""
    n = len(order)
    memo = {}
    sys.setrecursionlimit(100000)

    def d(u, v):
        if u == v: return False
        key = (u, v) if u < v else (v, u)
        if key in memo: return memo[key]
        r = False
        if u in lab and v in lab and lab[u] != lab[v]:
            r = True
        else:
            for a, cu in children[u].items():
                cv = children[v].get(a)
                if cv is not None and d(cu, cv):
                    r = True; break
        memo[key] = r
        return r
    return d


def greedy_clique(order, children, lab, d, limit=60):
    # candidates: nodes sorted by depth then index; restrict for cost
    n = len(order)
    cand = list(range(n))
    # prefer labelled + shallow nodes
    cand.sort(key=lambda i: (len(order[i]),))
    cand = cand[:400]
    best = []
    for start in cand[:40]:
        cl = [start]
        for v in cand:
            if v in cl: continue
            if all(d(v, c) for c in cl):
                cl.append(v)
                if len(cl) >= limit: break
        if len(cl) > len(best): best = cl
    return best


def sat_sep(sample, k, alphabet=None, clique=None, solver='cadical', want_model=False, conflict_depth=-1):
    order, children, lab = apta(sample)
    n = len(order)
    if alphabet is None:
        alphabet = sorted({a for w in sample for a in w})
    top = [0]
    def nv():
        top[0] += 1; return top[0]
    x = [[nv() for q in range(k)] for v in range(n)]
    y = {(q, a, r): nv() for q in range(k) for a in alphabet for r in range(k)}
    colours = sorted(set(int(b) for b in sample.values()))
    binary = all(isinstance(b, bool) for b in sample.values())
    z = [nv() for q in range(k)]
    zc = {(q, c): nv() for q in range(k) for c in colours}
    cls = []
    if not binary:
        for q in range(k):
            for c in colours:
                for d2 in colours:
                    if c < d2: cls.append([-zc[q, c], -zc[q, d2]])
    for v in range(n):
        cls.append([x[v][q] for q in range(k)])
        for q in range(k):
            for r in range(q + 1, k):
                cls.append([-x[v][q], -x[v][r]])
    for q in range(k):
        for a in alphabet:
            cls.append([y[q, a, r] for r in range(k)])
            for r in range(k):
                for s in range(r + 1, k):
                    cls.append([-y[q, a, r], -y[q, a, s]])
    for v in range(n):
        for a, c in children[v].items():
            for q in range(k):
                for r in range(k):
                    cls.append([-x[v][q], -y[q, a, r], x[c][r]])
                    cls.append([-x[v][q], -x[c][r], y[q, a, r]])
    for v, b in lab.items():
        for q in range(k):
            if binary:
                cls.append([-x[v][q], z[q] if b else -z[q]])
            else:
                cls.append([-x[v][q], zc[q, int(b)]])
    if conflict_depth >= 0:
        # redundant (implied) clauses: distinguishable shallow nodes get different states
        dd = distinguishable_pairs(order, children, lab)
        sh = [v for v in range(n) if len(order[v]) <= conflict_depth]
        for i1 in range(len(sh)):
            for i2 in range(i1 + 1, len(sh)):
                if dd(sh[i1], sh[i2]):
                    for q in range(k): cls.append([-x[sh[i1]][q], -x[sh[i2]][q]])
    if clique:
        if len(clique) > k:
            return False, None
        for i, v in enumerate(clique):
            cls.append([x[v][i]])
    else:
        cls.append([x[0][0]])
    S = Cadical153(bootstrap_with=cls) if solver == 'cadical' else Glucose4(bootstrap_with=cls)
    ok = S.solve()
    model = None
    if ok and want_model:
        m = set(l for l in S.get_model() if l > 0)
        delta = {}
        for (q, a, r), var in y.items():
            if var in m: delta[q, a] = r
        acc = {q for q in range(k) if z[q] in m} if binary else {q: c for (q, c), var in zc.items() if var in m}
        start = [q for q in range(k) if x[0][q] in m][0]
        model = (delta, acc, start)
    S.delete()
    return ok, model


def min_sep(sample, lo=1, hi=None, verbose=False, return_dfa=False):
    if not sample:
        return 1
    order, children, lab = apta(sample)
    d = distinguishable_pairs(order, children, lab)
    cl = greedy_clique(order, children, lab, d)
    lo = max(lo, len(cl), 1)
    k = lo
    while True:
        ok, model = sat_sep(sample, k, clique=cl, want_model=return_dfa)
        if verbose: print('  k', k, ok, flush=True)
        if ok:
            return (k, model) if return_dfa else k
        k += 1
        if hi is not None and k > hi:
            return None


def check_dfa(sample, dfa):
    delta, acc, start = dfa
    for w, b in sample.items():
        q = start
        for a in w:
            q = delta[q, a]
        if isinstance(acc, set):
            if (q in acc) != b: return False
        elif acc.get(q) != int(b):
            return False
    return True


# ---------------- products -----------------

def interleavings(u, v):
    if not u: yield v; return
    if not v: yield u; return
    for r in interleavings(u[1:], v):
        yield (u[0],) + r
    for r in interleavings(u, v[1:]):
        yield (v[0],) + r


def combine(op, a, b):
    if op == 'and': return a and b
    if op == 'xor': return a != b
    if op == 'or': return a or b
    if op == 'eq': return a == b
    if op == 'pair': return 2 * int(a) + int(b)
    raise ValueError(op)


def shuffle_product(I, J, op='and', shiftJ=None):
    """disjoint alphabets: J's letters shifted. Words = all interleavings."""
    if shiftJ is None:
        shiftJ = 1 + max([a for w in I for a in w] + [0])
    out = {}
    for u, a in I.items():
        for v, b in J.items():
            vv = tuple(c + shiftJ for c in v)
            lab = combine(op, a, b)
            for w in interleavings(u, vv):
                if w in out and out[w] != lab:
                    raise RuntimeError('clash')
                out[w] = lab
    return out


def sync_product(I, J, op='and', kJ=None):
    """pair alphabet, equal-length words only."""
    if kJ is None:
        kJ = 1 + max([a for w in J for a in w] + [0])
    out = {}
    for u, a in I.items():
        for v, b in J.items():
            if len(u) != len(v): continue
            w = tuple(x * kJ + y for x, y in zip(u, v))
            out[w] = combine(op, a, b)
    return out


def seq_product(I, J, op='and', sep_letter=None):
    m = 1 + max([a for w in list(I) + list(J) for a in w] + [0])
    if sep_letter is None: sep_letter = m
    out = {}
    for u, a in I.items():
        for v, b in J.items():
            out[u + (sep_letter,) + v] = combine(op, a, b)
    return out


def subst_product(I, J):
    """lexicographic / cascade product. I over binary alphabet {0,1} (outer),
    J inner sample. Word w = v_1 # v_2 # ... v_m # with v_i labelled in J; outer letter = label(v_i).
    Label of w = label in I of the bit-string (label(v_1)..label(v_m)) if that string is labelled in I.
    To keep sizes small we only use, for each outer word, all choices of inner words with the right labels."""
    m = 1 + max([a for w in J for a in w] + [1])
    sep = m
    pos = [v for v, b in J.items() if b]
    neg = [v for v, b in J.items() if not b]
    out = {}
    for u, a in I.items():
        lists = [(pos if c == 1 else neg) for c in u]
        for choice in itertools.product(*lists):
            w = ()
            for v in choice:
                w = w + v + (sep,)
            out[w] = a
    return out


def random_sample(rng, alph=2, maxlen=3, npos=3, nneg=3, fixed_len=False):
    words = set()
    if fixed_len:
        allw = list(itertools.product(range(alph), repeat=maxlen))
    else:
        allw = [w for L in range(0, maxlen + 1) for w in itertools.product(range(alph), repeat=L)]
    rng.shuffle(allw)
    ws = allw[:npos + nneg]
    return {w: (i < npos) for i, w in enumerate(ws)}


def disj_product(A, k, sigma=2, others='all'):
    """Disjunctive k-fold product of a layered sample A (all words length L over range(sigma)).
    Word = perfect shuffle of (x_1..x_k) (component j uses letters j*sigma + a), then test letter T+i.
    Label = label_A(x_i). Components j != i range over all of sigma^L (others='all') or over the
    labelled words of A (others='lab')."""
    L = len(next(iter(A)))
    assert all(len(w) == L for w in A)
    T = k * sigma
    pool = list(itertools.product(range(sigma), repeat=L)) if others == 'all' else list(A)
    out = {}
    for i in range(k):
        for xi, b in A.items():
            for rest in itertools.product(pool, repeat=k - 1):
                xs = list(rest[:i]) + [xi] + list(rest[i:])
                w = []
                for pos in range(L):
                    for j in range(k):
                        w.append(j * sigma + xs[j][pos])
                w.append(T + i)
                w = tuple(w)
                if w in out and out[w] != b:
                    raise RuntimeError('clash')
                out[w] = b
    return out


def disj_product_free(A, k, sigma=None, M=None):
    """The poly-NFA disjunctive power used in the theorems (finite version):
    labelled words  w #_i  with w over k disjoint copies of Sigma, |w| <= M (default k*L),
    label = label_A(pi_i(w)) when pi_i(w) is labelled in A (other components arbitrary)."""
    if sigma is None:
        sigma = 1 + max(a for w in A for a in w)
    L = max(len(w) for w in A)
    if M is None: M = k * L
    T = k * sigma
    out = {}
    for i in range(k):
        others = [j for j in range(k) if j != i]
        oletters = [j * sigma + a for j in others for a in range(sigma)]
        for x, b in A.items():
            xi = tuple(i * sigma + a for a in x)
            for lo in range(0, M - len(x) + 1):
                for y in itertools.product(oletters, repeat=lo):
                    for w in interleavings(xi, y):
                        ww = w + (T + i,)
                        if ww in out and out[ww] != b: raise RuntimeError('clash')
                        out[ww] = b
    return out


def dist_graph(A, nodes_filter=None):
    order, children, lab = apta(A)
    d = distinguishable_pairs(order, children, lab)
    V = list(range(len(order)))
    E = [(u, v) for u in V for v in V if u < v and d(u, v)]
    return order, V, E


def chi_sat(V, E):
    if not V: return 0
    k = 1
    while True:
        cls = []
        var = lambda v, c: v * k + c + 1
        for v in V: cls.append([var(v, c) for c in range(k)])
        for (u, v) in E:
            for c in range(k): cls.append([-var(u, c), -var(v, c)])
        S = Cadical153(bootstrap_with=cls); ok = S.solve(); S.delete()
        if ok: return k
        k += 1


def max_indep_sets(V, E):
    adj = {v: set() for v in V}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    nonadj = {v: set(V) - adj[v] - {v} for v in V}
    res = []
    def bk(R, P, X):
        if not P and not X: res.append(R); return
        for v in list(P):
            bk(R | {v}, P & nonadj[v], X & nonadj[v]); P = P - {v}; X = X | {v}
    bk(frozenset(), set(V), set())
    return res


def chi_frac(V, E):
    from scipy.optimize import linprog
    import numpy as np
    if not V: return 0.0
    I = max_indep_sets(V, E)
    idx = {v: j for j, v in enumerate(V)}
    Aub = np.zeros((len(V), len(I)))
    for c, S in enumerate(I):
        for v in S: Aub[idx[v], c] = -1
    r = linprog(np.ones(len(I)), A_ub=Aub, b_ub=-np.ones(len(V)), bounds=(0, None), method='highs')
    return r.fun
