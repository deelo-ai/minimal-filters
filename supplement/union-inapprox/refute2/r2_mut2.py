#!/usr/bin/env python3
"""Refuter-2 independent code for Theorem N (lean power filter G[P,k]).
Written from the text of README.md sec 5.2 only.  Nothing imported from ../code.

Filter representation: dict with
  V: list of vertex names, col: dict v->colour, init: set, delta: dict (v,sym)->set
"""
import itertools, random, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

BITS = '01'

# ---------------------------------------------------------------- box presentations
class NFA:
    def __init__(self, Q, I, D, F):
        self.Q, self.I, self.D, self.F = Q, set(I), D, set(F)  # D: (q,sym)->set
    def step(self, S, a):
        out = set()
        for q in S:
            out |= self.D.get((q, a), set())
        return out
    def run(self, S, w):
        for a in w:
            S = self.step(S, a)
        return S
    def acc(self, w):
        return bool(self.run(self.I, w) & self.F)

def table(P):
    l, L, Ns = P
    U = [''.join(t) for t in itertools.product(BITS, repeat=l)]
    X = [''.join(t) for t in itertools.product(BITS, repeat=L)]
    A = {(u, x): frozenset(k for k, N in enumerate(Ns) if N.acc(u + '#' + x)) for u in U for x in X}
    return U, X, A

def random_nfa(nq, dens, rnd, hashdens=None):
    Q = list(range(nq))
    D = {}
    for q in Q:
        for a in '01#':
            d = dens if a != '#' else (hashdens if hashdens is not None else dens)
            S = {q2 for q2 in Q if rnd.random() < d}
            if S:
                D[(q, a)] = S
    I = {q for q in Q if rnd.random() < 0.4} or {0}
    F = {q for q in Q if rnd.random() < 0.4} or {nq - 1}
    return NFA(Q, I, D, F)

def trie_nfa(l, L, accset, rnd, junk=True):
    """NFA accepting exactly {u#x : (u,x) in accset}, plus junk structure (cycles, extra #-moves,
    extra initial states) that cannot add accepted strings of shape u#x."""
    D = {}
    nid = [0]
    def new():
        nid[0] += 1
        return nid[0] - 1
    root = new()
    nodes = {'': root}
    for (u, x) in accset:
        s = u + '#' + x
        for i in range(len(s)):
            p, c = s[:i], s[:i + 1]
            if c not in nodes:
                nodes[c] = new()
            D.setdefault((nodes[p], s[i]), set()).add(nodes[c])
    F = {nodes[u + '#' + x] for (u, x) in accset}
    I = {root}
    if junk:
        # dead cycle reachable from everywhere, with # moves; has no final state
        d1, d2 = new(), new()
        for (q, a) in list(D.keys()):
            pass
        for q in range(nid[0]):
            if rnd.random() < 0.3:
                D.setdefault((q, rnd.choice('01#')), set()).add(d1)
        D[(d1, '0')] = {d2}; D[(d1, '#')] = {d1, d2}; D[(d2, '1')] = {d1}; D[(d2, '#')] = {d2}
        # # moves out of final states (strings with 2 #) to a final loop: accept u#x#..., harmless
        f2 = new()
        for f in F:
            D.setdefault((f, '#'), set()).add(f2)
        D[(f2, '0')] = {f2}; D[(f2, '1')] = {f2}
        Ff = F | {f2}
        if rnd.random() < 0.5:
            I = I | {d1}
        return NFA(list(range(nid[0])), I, D, Ff)
    return NFA(list(range(nid[0])), I, D, F)

def union_nfa(N1, N2):
    off = len(N1.Q)
    D = {k: set(v) for k, v in N1.D.items()}
    for (q, a), S in N2.D.items():
        D[(q + off, a)] = {s + off for s in S}
    return NFA(list(range(off + len(N2.Q))), N1.I | {q + off for q in N2.I}, D,
               N1.F | {q + off for q in N2.F})

def random_box(l, L, r, rnd, mode):
    U = [''.join(t) for t in itertools.product(BITS, repeat=l)]
    X = [''.join(t) for t in itertools.product(BITS, repeat=L)]
    while True:
        if mode == 'rand':
            Ns = [random_nfa(rnd.randint(2, 4), rnd.uniform(0.2, 0.6), rnd) for _ in range(r)]
        else:
            # random table with each A(u,x) nonempty and of size 1..r-1 mostly
            acc = [set() for _ in range(r)]
            for u in U:
                for x in X:
                    s = rnd.randint(1, max(1, r - 1)) if rnd.random() < 0.85 else r
                    for k in rnd.sample(range(r), s):
                        acc[k].add((u, x))
            Ns = [trie_nfa(l, L, acc[k], rnd) for k in range(r)]
            if mode == 'mix':
                Ns = [union_nfa(N, random_nfa(3, 0.3, rnd)) if rnd.random() < 0.5 else N for N in Ns]
        P = (l, L, Ns)
        _, _, A = table(P)
        if all(A[(u, x)] for u in U for x in X):
            return P

# ---------------------------------------------------------------- tau, power
def shareable(S, X, A, r):
    return all(set.intersection(*[set(A[(u, x)]) for u in S]) for x in X) if S else True

def power_table(U, X, A, k, r):
    lam = (k - 1).bit_length()
    Uk = [''.join(t) for t in itertools.product(U, repeat=k)]
    Xk = []
    Ak = {}
    l = len(U[0])
    for j in range(2 ** lam):
        code = format(j, 'b').zfill(lam) if lam > 0 else ''
        for x in X:
            y = code + x
            Xk.append(y)
            for u in Uk:
                Ak[(u, y)] = A[(u[j * l:(j + 1) * l], x)] if j < k else frozenset(range(r))
    return Uk, Xk, Ak

def tau_sat(U, X, A, r, lo=1, hi=None):
    """min partition of U into shareable sets, by SAT."""
    n = len(U)
    hi = hi or n
    for c in range(lo, hi + 1):
        vid = [0]
        def nv():
            vid[0] += 1
            return vid[0]
        col = {(u, i): nv() for u in U for i in range(c)}
        z = {(i, x, k): nv() for i in range(c) for x in X for k in range(r)}
        cl = []
        for u in U:
            cl.append([col[(u, i)] for i in range(c)])
        # symmetry: first element colour 0
        cl.append([col[(U[0], 0)]])
        for i in range(c):
            for x in X:
                cl.append([z[(i, x, k)] for k in range(r)])
                for k in range(r):
                    for u in U:
                        if k not in A[(u, x)]:
                            cl.append([-z[(i, x, k)], -col[(u, i)]])
        s = Cadical153(bootstrap_with=cl)
        ok = s.solve()
        if ok:
            m = set(s.get_model())
            g = {}
            for u in U:
                for i in range(c):
                    if col[(u, i)] in m:
                        g[u] = i
                        break
            s.delete()
            return c, g
        s.delete()
    return None

# ---------------------------------------------------------------- Construction G
def build_G(P, k):
    l, L, Ns = P
    r = len(Ns)
    lam = (k - 1).bit_length()
    code = lambda j: format(j, 'b').zfill(lam) if lam > 0 else ''
    col, init, D = {}, set(), {}
    def add(v, c):
        col.setdefault(v, c)
    def tr(v, a, w):
        D.setdefault((v, a), set()).add(w)
    for K, N in enumerate(Ns):
        h = ('h', K); add(h, ('a', K))
        for i in range((k - 1) * l + 1):
            add(('s', K, i), 'e')
        init.add(('s', K, 0))
        for i in range((k - 1) * l):
            for b in BITS:
                tr(('s', K, i), b, ('s', K, i + 1))
        for j in range(k):
            for q in N.Q:
                for i in range(1, l + 1):
                    add(('blk', K, j, i, q), 'e')
            for b in BITS:
                for q in N.step(N.I, b):
                    tr(('s', K, j * l), b, ('blk', K, j, 1, q))
            for i in range(1, l):
                for q in N.Q:
                    for b in BITS:
                        for q2 in N.D.get((q, b), ()):
                            tr(('blk', K, j, i, q), b, ('blk', K, j, i + 1, q2))
            if j < k - 1:
                for q in N.Q:
                    add(('aft', K, j, q), 'e')
                    for b in BITS:
                        tr(('blk', K, j, l, q), b, ('aft', K, j, q))
                        tr(('aft', K, j, q), b, ('aft', K, j, q))
            srcs = [('blk', K, j, l, q) for q in N.Q] + ([('aft', K, j, q) for q in N.Q] if j < k - 1 else [])
            for v in srcs:
                q = v[-1]
                for p in N.D.get((q, '#'), ()):
                    tgt = ('chk', K, j, 0, p) if lam > 0 else ('run', K, 0, p)
                    tr(v, '#', tgt)
            if lam > 0:
                for p in N.Q:
                    for d in range(lam):
                        add(('chk', K, j, d, p), 'e')
                        nxt = ('chk', K, j, d + 1, p) if d < lam - 1 else ('run', K, 0, p)
                        tr(('chk', K, j, d, p), code(j)[d], nxt)
        for i in range(L):
            for q in N.Q:
                add(('run', K, i, q), 'e')
                for b in BITS:
                    if i < L - 1:
                        for q2 in N.D.get((q, b), ()):
                            tr(('run', K, i, q), b, ('run', K, i + 1, q2))
                    else:
                        if N.D.get((q, b), set()) & N.F:
                            tr(('run', K, i, q), b, h)
    if k < 2 ** lam:
        ck = code(k)
        add('vskip', 'e'); init.add('vskip')
        for b in BITS:
            tr('vskip', b, 'vskip')
        E = lambda d: ('W', 0) if d == lam else ('E', d)
        Gd = lambda d: ('W', 0) if d == lam else ('G', d)
        tr('vskip', '#', E(0))
        for d in range(lam):
            add(('E', d), 'e'); add(('G', d), 'e')
            for b in BITS:
                if b >= ck[d] and False:
                    tr(('E', d), b, Gd(d + 1))
                elif b == ck[d]:
                    tr(('E', d), b, E(d + 1))
                tr(('G', d), b, Gd(d + 1))
        for i in range(L):
            add(('W', i), 'e')
            for b in BITS:
                if i < L - 1:
                    tr(('W', i), b, ('W', i + 1))
                else:
                    for K in range(r):
                        tr(('W', i), b, ('h', K))
    return dict(col=col, init=frozenset(init), D=D, Y='01#', lam=lam)

def reach(G, s):
    S = set(G['init'])
    for a in s:
        T = set()
        for v in S:
            T |= G['D'].get((v, a), set())
        S = T
    return S

def det(G, limit=200000):
    """reachable information states (non-empty) of G; returns list, colour sets, transitions."""
    st = [G['init']]
    idx = {G['init']: 0}
    tr = {}
    i = 0
    while i < len(st):
        S = st[i]
        for a in G['Y']:
            T = set()
            for v in S:
                T |= G['D'].get((v, a), set())
            if T:
                T = frozenset(T)
                if T not in idx:
                    idx[T] = len(st); st.append(T)
                    if len(st) > limit:
                        raise RuntimeError('too many info states')
                tr[(i, a)] = idx[T]
        i += 1
    cols = [frozenset(G['col'][v] for v in S) for S in st]
    return st, cols, tr

# ---------------------------------------------------------------- exact min simulator by SAT
def incompat_pairs(cols, tr, Y):
    n = len(cols)
    inc = set()
    for a in range(n):
        for b in range(a + 1, n):
            if not (cols[a] & cols[b]):
                inc.add((a, b))
    # propagate backwards
    pred = {}
    for (i, y), j in tr.items():
        pred.setdefault((j, y), []).append(i)
    work = list(inc)
    while work:
        a, b = work.pop()
        for y in Y:
            for pa in pred.get((a, y), []):
                for pb in pred.get((b, y), []):
                    if pa == pb:
                        continue
                    e = (min(pa, pb), max(pa, pb))
                    if e not in inc:
                        inc.add(e); work.append(e)
    return inc

def greedy_clique(n, inc):
    adj = {i: set() for i in range(n)}
    for a, b in inc:
        adj[a].add(b); adj[b].add(a)
    best = []
    order = sorted(range(n), key=lambda i: -len(adj[i]))
    for start in order[:30]:
        C = [start]
        cand = set(adj[start])
        while cand:
            v = max(cand, key=lambda i: len(adj[i] & cand))
            C.append(v); cand &= adj[v]
        if len(C) > len(best):
            best = C
    return best

def sim_sat(cols, tr, Y, N, clique, timeout=None):
    n = len(cols)
    allc = sorted(set().union(*cols), key=str)
    vid = [0]
    def nv():
        vid[0] += 1
        return vid[0]
    x = {(v, q): nv() for v in range(n) for q in range(N)}
    t = {(q, y, p): nv() for q in range(N) for y in Y for p in range(N)}
    c = {(q, a): nv() for q in range(N) for a in allc}
    cl = []
    top = vid[0]
    for v in range(n):
        cl.append([x[(v, q)] for q in range(N)])
    for q in range(N):
        for y in Y:
            cl.append([t[(q, y, p)] for p in range(N)])
            for p1 in range(N):
                for p2 in range(p1 + 1, N):
                    cl.append([-t[(q, y, p1)], -t[(q, y, p2)]])
        for v in range(n):
            cl.append([-x[(v, q)]] + [c[(q, a)] for a in cols[v]])
    for q in range(N):
        for a1 in range(len(allc)):
            for a2 in range(a1 + 1, len(allc)):
                cl.append([-c[(q, allc[a1])], -c[(q, allc[a2])]])
    for (v, y), w in tr.items():
        for q in range(N):
            for p in range(N):
                cl.append([-x[(v, q)], -t[(q, y, p)], x[(w, p)]])
    # symmetry breaking: initial info state 0; clique pinned. init might be in clique.
    cq = list(clique)
    if 0 not in cq:
        pinned = cq[:N]
    else:
        pinned = cq[:N]
    for i, v in enumerate(pinned):
        cl.append([x[(v, i)]])
    from pysat.solvers import Glucose4
    s = Glucose4(bootstrap_with=cl)
    if timeout:
        s.conf_budget(timeout)
        res = s.solve_limited()
    else:
        res = s.solve()
    s.delete()
    return res

def exact_min(G, lo, hi, maxstates=3000):
    st, cols, tr = det(G)
    if len(st) > maxstates:
        return None, len(st), None
    inc = incompat_pairs(cols, tr, G['Y'])
    C = greedy_clique(len(st), inc)
    lo = max(lo, len(C))
    # binary-ish linear search upward from lo
    N = lo
    while N <= hi:
        if sim_sat(cols, tr, G['Y'], N, C):
            return N, len(st), len(C)
        N += 1
    return ('>hi', hi), len(st), len(C)

def Yb(l, L, k, r, c):
    lam = (k - 1).bit_length()
    return sum(c ** (i // l) * 2 ** (i % l) for i in range(k * l + 1)) + c ** (k - 1) + c ** k * (2 ** (lam + L) - 1) + r
