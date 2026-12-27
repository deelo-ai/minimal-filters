"""From-scratch library: NFAs, box presentations, the filter F[P] (Construction 3.1 of
open2_approx.md), exact minimum deterministic output-simulator size via SAT, the
'cheap power' presentation of README.md Lemma 5.1, and covering numbers by brute force.
Written independently of the repository code."""
import itertools, random
from functools import lru_cache

# ---------------- NFAs ----------------
class NFA:
    def __init__(self, init, trans, fin):
        self.init = frozenset(init)          # set of states
        self.trans = {}                      # (state,sym) -> set
        for (q, a), S in trans.items():
            if S:
                self.trans[(q, a)] = frozenset(S)
        self.fin = frozenset(fin)
    def states(self):
        S = set(self.init) | set(self.fin)
        for (q, a), T in self.trans.items():
            S.add(q); S |= T
        return S
    def ntrans(self):
        return sum(len(T) for T in self.trans.values())
    def step(self, X, a):
        out = set()
        for q in X:
            out |= self.trans.get((q, a), frozenset())
        return out
    def run(self, X, w):
        X = set(X)
        for a in w:
            X = self.step(X, a)
            if not X: break
        return X
    def accepts(self, w):
        return bool(self.run(self.init, w) & self.fin)

def bits(n, L):
    return [tuple((x >> (L - 1 - i)) & 1 for i in range(L)) for x in range(n)] if False else \
        [tuple(t) for t in itertools.product((0, 1), repeat=L)]

def random_nfa(nq, rng, pdens=0.35, nin=None, nfin=None):
    Q = list(range(nq))
    init = rng.sample(Q, nin or rng.randint(1, max(1, nq // 2)))
    fin = rng.sample(Q, nfin or rng.randint(1, max(1, nq // 2)))
    trans = {}
    for q in Q:
        for a in (0, 1, '#'):
            S = {p for p in Q if rng.random() < pdens}
            if S: trans[(q, a)] = S
    return NFA(init, trans, fin)

def trie_nfa(words, tag):
    """NFA accepting exactly the given set of words (tuples over {0,1,'#'})."""
    trans = {}; init = [(tag, ())]; fin = set()
    for w in words:
        for i in range(len(w)):
            trans.setdefault(((tag, w[:i]), w[i]), set()).add((tag, w[:i + 1]))
        fin.add((tag, w))
    return NFA(init, trans, fin)

def union_nfa(nfas):
    init = set(); trans = {}; fin = set()
    for i, N in enumerate(nfas):
        init |= {(i, q) for q in N.init}; fin |= {(i, q) for q in N.fin}
        for (q, a), T in N.trans.items():
            trans.setdefault(((i, q), a), set()).update((i, p) for p in T)
    return NFA(init, trans, fin)

# ---------------- box presentations ----------------
class Box:
    def __init__(self, ell, L, nfas):
        self.ell, self.L, self.N = ell, L, list(nfas)
        self.r = len(self.N)
    def A(self, u, x):
        w = tuple(u) + ('#',) + tuple(x)
        return frozenset(k + 1 for k, N in enumerate(self.N) if N.accepts(w))
    def table(self):
        U = bits(0, self.ell); X = bits(0, self.L)
        return {(u, x): self.A(u, x) for u in U for x in X}
    def size(self):
        return self.ell + self.L + self.r + sum(len(N.states()) + N.ntrans() for N in self.N)

def shareable(S, T, X):
    for x in X:
        inter = None
        for u in S:
            a = T[(u, x)]
            inter = a if inter is None else inter & a
            if not inter: return False
    return True

def tau_brute(ell, L, T, r):
    """least number of shareable sets partitioning U (exact, by search)."""
    U = bits(0, ell); X = bits(0, L)
    n = len(U)
    best = [n]
    def rec(i, classes):
        if len(classes) >= best[0]: return
        if i == n:
            best[0] = len(classes); return
        u = U[i]
        for c in classes:
            c.append(u)
            if shareable(c, T, X): rec(i + 1, classes)
            c.pop()
        classes.append([u]); rec(i + 1, classes); classes.pop()
    rec(0, [])
    return best[0]

def make_total(box, rng):
    """add trie paths to N_1 so that every A(u,x) is non-empty (keeps randomness elsewhere)."""
    T = box.table(); missing = [tuple(u) + ('#',) + tuple(x) for (u, x), a in T.items() if not a]
    if missing:
        box.N[0] = union_nfa([box.N[0], trie_nfa(missing, 'fill')])
    return box

# ---------------- cheap power (Lemma 5.1 of README.md) ----------------
def code(j, lam):
    return tuple((j >> (lam - 1 - i)) & 1 for i in range(lam))

def cheap_power_nfa(N, k, ell, L, t):
    lam = max(0, (k - 1).bit_length())
    Q = N.states(); trans = {}
    def add(p, a, q): trans.setdefault((p, a), set()).add(q)
    init = {('s', 0)}
    for i in range((k - 1) * ell):
        for b in (0, 1): add(('s', i), b, ('s', i + 1))
    for j in range(k):
        for b in (0, 1):
            for p in N.step(N.init, b): add(('s', j * ell), b, ('blk', j, 1, p))
        for i in range(1, ell):
            for q in Q:
                for b in (0, 1):
                    for p in N.trans.get((q, b), ()): add(('blk', j, i, q), b, ('blk', j, i + 1, p))
        for q in Q:
            if j < k - 1:
                for b in (0, 1):
                    add(('blk', j, ell, q), b, ('aft', j, q)); add(('aft', j, q), b, ('aft', j, q))
            tgt = (lambda p: ('chk', j, 0, p)) if lam > 0 else (lambda p: ('run', 0, p))
            for p in N.trans.get((q, '#'), ()):
                add(('blk', j, ell, q), '#', tgt(p))
                if j < k - 1: add(('aft', j, q), '#', tgt(p))
            if lam > 0:
                cj = code(j, lam)
                for d in range(lam):
                    nxt = ('chk', j, d + 1, q) if d + 1 < lam else ('run', 0, q)
                    add(('chk', j, d, q), cj[d], nxt)
    for i in range(L):
        for q in Q:
            for b in (0, 1):
                for p in N.trans.get((q, b), ()): add(('run', i, q), b, ('run', i + 1, p))
    if t == 0:
        fin = {('run', L, q) for q in N.fin}
    else:
        for q in N.fin:
            for b in (0, 1): add(('run', L, q), b, ('pad', 1))
        for i in range(1, t):
            for b in (0, 1): add(('pad', i), b, ('pad', i + 1))
        fin = {('pad', t)}
    if k < (1 << lam):            # void positions j >= k
        init.add('vskip'); kc = code(k, lam)
        for b in (0, 1): add('vskip', b, 'vskip'); add('vacc', b, 'vacc')
        add('vskip', '#', ('vcmp', 0))
        for d in range(lam):
            for b in (0, 1):
                if b > kc[d]: add(('vcmp', d), b, 'vacc')
                elif b == kc[d]: add(('vcmp', d), b, ('vcmp', d + 1) if d + 1 < lam else 'vacc')
        fin = set(fin) | {'vacc'}
    return NFA(init, trans, fin)

def cheap_power(box, k, t):
    lam = max(0, (k - 1).bit_length())
    return Box(k * box.ell, lam + box.L + t, [cheap_power_nfa(N, k, box.ell, box.L, t) for N in box.N])

def intended_power_table(box, k, t):
    lam = max(0, (k - 1).bit_length()); T0 = box.table(); r = box.r
    T = {}
    for u in bits(0, k * box.ell):
        for pos in bits(0, lam + box.L + t):
            jb, x = pos[:lam], pos[lam:lam + box.L]
            j = int(''.join(map(str, jb)), 2) if lam else 0
            T[(u, pos)] = T0[(u[j * box.ell:(j + 1) * box.ell], x)] if j < k else frozenset(range(1, r + 1))
    return T

# ---------------- the filter F[P] (Construction 3.1 of open2) ----------------
def build_filter(box):
    ell, L, r = box.ell, box.L, box.r
    smax = max(ell, L - 1, 1)
    V = {}; trans = {}
    def vert(v, col): V[v] = col
    def add(p, a, q): trans.setdefault((p, a), set()).add(q)
    for j in range(ell + 1): vert(('t', j), ('d', j))
    for j in range(1, ell + 1):
        for i in range(1, j + 1):
            for b in (0, 1): vert(('m', i, b, j), ('d', j))
    for k, N in enumerate(box.N):
        for p in N.states():
            for j in range(ell + 1): vert(('nu', k, p, j), ('d', j))
            for j in range(L): vert(('mu', k, p, j), ('e', j)); vert(('ze', k, p, j), ('e', j))
    for j in range(L): vert(('w', j), ('e', j))
    for j in range(1, L):
        for i in range(1, j + 1):
            for b in (0, 1): vert(('n', i, b, j), ('e', j))
    vert(('o', 0), ('beta', 0)); vert(('o', 1), ('beta', 1))
    for k in range(r): vert(('h', k), ('a', k))
    V0 = {('t', 0)} | {('nu', k, p, 0) for k, N in enumerate(box.N) for p in N.init}
    # T1
    for j in range(ell):
        for b in (0, 1): add(('t', j), b, ('t', j + 1)); add(('t', j), b, ('m', j + 1, b, j + 1))
    for k in range(r): add(('t', 0), ('$', k), ('h', k))
    add(('t', ell), '#', ('w', 0))
    # T2
    for j in range(1, ell + 1):
        for i in range(1, j + 1):
            for b in (0, 1):
                if j < ell:
                    for bb in (0, 1): add(('m', i, b, j), bb, ('m', i, b, j + 1))
                add(('m', i, b, j), ('sig', i), ('o', b))
    for k, N in enumerate(box.N):
        Q = N.states()
        for p in Q:
            for j in range(ell):        # T3
                for b in (0, 1):
                    for pp in N.trans.get((p, b), ()): add(('nu', k, p, j), b, ('nu', k, pp, j + 1))
            for pp in N.trans.get((p, '#'), ()):
                add(('nu', k, p, ell), '#', ('mu', k, pp, 0)); add(('nu', k, p, ell), '#', ('ze', k, pp, 0))
            for j in range(L):          # T6, T7
                for b in (0, 1):
                    for pp in N.trans.get((p, b), ()):
                        if j < L - 1: add(('mu', k, p, j), b, ('mu', k, pp, j + 1))
                    if j == L - 1 and (N.trans.get((p, b), frozenset()) & N.fin): add(('mu', k, p, j), b, ('h', k))
                    if j < L - 1: add(('ze', k, p, j), b, ('ze', k, p, j + 1))
                add(('ze', k, p, j), '!', ('ze', k, p, 0)); add(('ze', k, p, j), '!', ('mu', k, p, 0))
    for j in range(L):                  # T4, T5
        if j < L - 1:
            for b in (0, 1): add(('w', j), b, ('w', j + 1)); add(('w', j), b, ('n', j + 1, b, j + 1))
        add(('w', j), '!', ('w', 0))
    for j in range(1, L):
        for i in range(1, j + 1):
            for b in (0, 1):
                if j < L - 1:
                    for bb in (0, 1): add(('n', i, b, j), bb, ('n', i, b, j + 1))
                add(('n', i, b, j), ('sig', i), ('o', b))
    Y = [0, 1, '#', '!'] + [('sig', i) for i in range(1, smax + 1)] + [('$', k) for k in range(r)]
    return V, V0, Y, trans

def filter_size(V, trans):
    return len(V), sum(len(T) for T in trans.values())

def determinize(V, V0, Y, trans):
    start = frozenset(V0); idx = {start: 0}; D = [start]; Dt = {}
    i = 0
    while i < len(D):
        S = D[i]
        for y in Y:
            T = set()
            for v in S: T |= trans.get((v, y), set())
            if T:
                T = frozenset(T)
                if T not in idx: idx[T] = len(D); D.append(T)
                Dt[(i, y)] = idx[T]
        i += 1
    cols = [frozenset(V[v] for v in S) for S in D]
    return D, Dt, cols

def incompat(D, Dt, cols, Y):
    n = len(D); bad = set()
    for a in range(n):
        for b in range(a + 1, n):
            if not (cols[a] & cols[b]): bad.add((a, b))
    pred = {}
    for (a, y), a2 in Dt.items():
        pred.setdefault((a2, y), []).append(a)
    stack = list(bad)
    while stack:
        a2, b2 = stack.pop()
        for y in Y:
            for a in pred.get((a2, y), ()):
                for b in pred.get((b2, y), ()):
                    p = (min(a, b), max(a, b))
                    if a != b and p not in bad: bad.add(p); stack.append(p)
                for b in pred.get((a2, y), ()):
                    pass
            for a in pred.get((b2, y), ()):
                for b in pred.get((a2, y), ()):
                    p = (min(a, b), max(a, b))
                    if a != b and p not in bad: bad.add(p); stack.append(p)
    return bad

def greedy_clique(n, bad):
    adj = {i: set() for i in range(n)}
    for a, b in bad: adj[a].add(b); adj[b].add(a)
    best = []
    for s in sorted(range(n), key=lambda i: -len(adj[i]))[:25]:
        C = [s]; cand = set(adj[s])
        while cand:
            v = max(cand, key=lambda i: len(adj[i] & cand)); C.append(v); cand &= adj[v]
        if len(C) > len(best): best = C
    return best

def sim_sat(D, Dt, cols, Y, K, clique):
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    pool = IDPool(); X = lambda d, q: pool.id(('x', d, q)); Tv = lambda q, y, p: pool.id(('t', q, y, p))
    allc = sorted(set().union(*cols), key=str); Cv = lambda q, c: pool.id(('c', q, c))
    cl = []
    if len(clique) > K: return False
    for i, d in enumerate(clique): cl.append([X(d, i)])
    if 0 not in clique: cl.append([X(0, q) for q in range(K)])
    for (d, y), d2 in Dt.items():
        for q in range(K):
            cl.append([-X(d, q)] + [Tv(q, y, p) for p in range(K)])
            for p in range(K): cl.append([-X(d, q), -Tv(q, y, p), X(d2, p)])
    for q in range(K):
        for y in Y:
            enc = CardEnc.atmost([Tv(q, y, p) for p in range(K)], bound=1, vpool=pool, encoding=EncType.seqcounter)
            cl += enc.clauses
        cl.append([Cv(q, c) for c in allc])
    for d in range(len(D)):
        for q in range(K):
            for c in allc:
                if c not in cols[d]: cl.append([-X(d, q), -Cv(q, c)])
    s = Cadical153(bootstrap_with=cl); ok = s.solve(); s.delete(); return ok

def min_filter_check(box, predicted):
    """returns (sat at predicted, unsat at predicted-1, #Dstates, clique)"""
    V, V0, Y, trans = build_filter(box)
    D, Dt, cols = determinize(V, V0, Y, trans)
    bad = incompat(D, Dt, cols, Y); cl = greedy_clique(len(D), bad)
    a = sim_sat(D, Dt, cols, Y, predicted, cl)
    b = sim_sat(D, Dt, cols, Y, predicted - 1, cl) if predicted - 1 >= len(cl) else False
    return a, (not b), len(D), len(cl)
