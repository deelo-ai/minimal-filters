"""Independent filter library (written from scratch for track approx-deps).

Filter: dict with keys
  V      : list of vertex names
  V0     : set of initial vertices
  Y      : list of observation symbols
  T      : dict (v, y) -> set of successor vertices
  col    : dict v -> frozenset of colours (non-empty)
Union semantics; output simulation as in pfdm.tex Def. sim.
"""
import itertools, random
from collections import deque
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def post(F, S, y):
    out = set()
    T = F['T']
    for v in S:
        out |= T.get((v, y), set())
    return frozenset(out)


def colours(F, S):
    c = set()
    for v in S:
        c |= F['col'][v]
    return frozenset(c)


def determinize(F, limit=10**6):
    """Reachable non-empty information states. Returns (states, d0, delta, C)."""
    d0 = frozenset(F['V0'])
    idx = {d0: 0}
    states = [d0]
    delta = {}
    q = deque([d0])
    while q:
        d = q.popleft()
        i = idx[d]
        for y in F['Y']:
            e = post(F, d, y)
            if not e:
                continue
            if e not in idx:
                idx[e] = len(states)
                states.append(e)
                q.append(e)
                if len(states) > limit:
                    raise RuntimeError('determinization too large')
            delta[(i, y)] = idx[e]
    C = [colours(F, d) for d in states]
    return states, 0, delta, C


def run_string(F, s):
    S = frozenset(F['V0'])
    for y in s:
        S = post(F, S, y)
        if not S:
            return S
    return S


def simulates(Fp, F, D=None):
    """Fp deterministic: dict with q0, delta (q,y)->q', col q->frozenset.
    Check Fp output-simulates F, by product exploration over the determinization."""
    if D is None:
        D = determinize(F)
    states, d0, delta, C = D
    seen = {(d0, Fp['q0'])}
    q = deque(seen)
    while q:
        d, p = q.popleft()
        if not Fp['col'][p] or not Fp['col'][p] <= C[d]:
            return False, ('colour', d, p)
        for y in F['Y']:
            if (d, y) in delta:
                if (p, y) not in Fp['delta']:
                    return False, ('undefined', d, p, y)
                nxt = (delta[(d, y)], Fp['delta'][(p, y)])
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return True, len(seen)


def incompat_pairs(D, Y):
    """d ~ d' incompatible iff some w with both defined leads to disjoint colour sets."""
    states, d0, delta, C = D
    n = len(states)
    inc = set()
    for a in range(n):
        for b in range(a + 1, n):
            if not (C[a] & C[b]):
                inc.add((a, b))
    # predecessor map on pairs
    pred = {}
    for (d, y), e in delta.items():
        pred.setdefault((e, y), []).append(d)
    work = list(inc)
    while work:
        a, b = work.pop()
        for y in Y:
            for x in pred.get((a, y), ()):
                for z in pred.get((b, y), ()):
                    if x == z:
                        continue
                    pr = (min(x, z), max(x, z))
                    if pr not in inc:
                        inc.add(pr); work.append(pr)
    return inc


def greedy_clique(n, inc, rng=None):
    best = []
    order = list(range(n))
    deg = [0] * n
    for a, b in inc:
        deg[a] += 1; deg[b] += 1
    for start in sorted(order, key=lambda v: -deg[v])[:min(n, 30)]:
        K = [start]
        for v in sorted(order, key=lambda v: -deg[v]):
            if v not in K and all((min(v, u), max(v, u)) in inc for u in K):
                K.append(v)
        if len(K) > len(best):
            best = K
    return best


def sat_min_le(D, Y, N, solver='cadical153', clique=None, budget=None):
    """Is there a deterministic filter with N states output-simulating the
    filter whose determinization is D?  Exact encoding over product pairs
    P(d,i) (an over-approximation of the reachable pairs is allowed, which is
    sound and complete).  WLOG each state carries exactly one colour.
    Symmetry breaking: a set of pairwise incompatible D-states is pinned to
    distinct states 0..|K|-1 (sound by relabelling)."""
    states, d0, delta, C = D
    if clique is None:
        clique = greedy_clique(len(states), incompat_pairs(D, Y))
    if len(clique) > N:
        return False
    allc = sorted(set().union(*C))
    pool = IDPool()
    P = lambda d, i: pool.id(('P', d, i))
    Tv = lambda i, y, j: pool.id(('T', i, y, j))
    Cv = lambda i, c: pool.id(('C', i, c))
    Iv = lambda i: pool.id(('I', i))
    cl = []
    cl.append([Iv(i) for i in range(N)])
    for a, b in itertools.combinations(range(N), 2):
        cl.append([-Iv(a), -Iv(b)])
    for i in range(N):
        cl.append([-Iv(i), P(d0, i)])
    for idx, d in enumerate(clique):
        cl.append([P(d, idx)])
    for i in range(N):
        for y in Y:
            lits = [Tv(i, y, j) for j in range(N)]
            for a, b in itertools.combinations(lits, 2):
                cl.append([-a, -b])
        lits = [Cv(i, c) for c in allc]
        cl.append(lits)
        for a, b in itertools.combinations(lits, 2):
            cl.append([-a, -b])
    for d in range(len(states)):
        bad = [c for c in allc if c not in C[d]]
        for i in range(N):
            for c in bad:
                cl.append([-P(d, i), -Cv(i, c)])
            for y in Y:
                if (d, y) in delta:
                    e = delta[(d, y)]
                    cl.append([-P(d, i)] + [Tv(i, y, j) for j in range(N)])
                    for j in range(N):
                        cl.append([-P(d, i), -Tv(i, y, j), P(e, j)])
    with Solver(name=solver if budget is None else 'glucose4', bootstrap_with=cl) as s:
        if budget is None:
            return s.solve()
        import threading
        tm = threading.Timer(budget, lambda: s.interrupt())
        tm.start()
        r = s.solve_limited(expect_interrupt=True)
        tm.cancel()
        return r  # None on timeout


def exact_min(F, lo=1, hi=None, D=None, verbose=False):
    if D is None:
        D = determinize(F)
    if hi is None:
        hi = len(D[0])
    # find least N in [lo,hi] with SAT, assuming monotone
    best = None
    N = lo
    while N <= hi:
        r = sat_min_le(D, F['Y'], N)
        if verbose:
            print('   N=%d -> %s' % (N, r), flush=True)
        if r:
            return N
        N += 1
    return None


class NFA:
    def __init__(self, nq, I, delta, Fin):
        self.nq = nq
        self.I = set(I)
        self.delta = delta  # dict (q, sym) -> set
        self.Fin = set(Fin)

    def step(self, S, a):
        out = set()
        for q in S:
            out |= self.delta.get((q, a), set())
        return out

    def run(self, w, S=None):
        S = set(self.I) if S is None else set(S)
        for a in w:
            S = self.step(S, a)
        return S

    def accepts(self, w):
        return bool(self.run(w) & self.Fin)

    def ntrans(self):
        return sum(len(v) for v in self.delta.values())


def random_nfa(rng, nq, p=0.35, syms=('0', '1', '#'), pI=0.5, pF=0.5):
    delta = {}
    for q in range(nq):
        for a in syms:
            S = {q2 for q2 in range(nq) if rng.random() < p}
            if S:
                delta[(q, a)] = S
    I = {q for q in range(nq) if rng.random() < pI} or {0}
    Fin = {q for q in range(nq) if rng.random() < pF} or {nq - 1}
    return NFA(nq, I, delta, Fin)


def bits(n):
    return [''.join(t) for t in itertools.product('01', repeat=n)]


def answer_table(nfas, l, L):
    U, X = bits(l), bits(L)
    A = {}
    for u in U:
        for x in X:
            A[(u, x)] = frozenset(k for k, N in enumerate(nfas) if N.accepts(u + '#' + x))
    return U, X, A


def shareable(S, X, A, r):
    for x in X:
        inter = set(range(r))
        for u in S:
            inter &= A[(u, x)]
            if not inter:
                return False
    return True


def tau(U, X, A, r):
    """Least number of shareable classes partitioning U (backtracking)."""
    U = list(U)
    n = len(U)
    for c in range(1, n + 1):
        cls = [[] for _ in range(c)]

        def bt(i, used):
            if i == n:
                return True
            for j in range(min(used + 1, c)):
                cls[j].append(U[i])
                if shareable(cls[j], X, A, r) and bt(i + 1, max(used, j + 1)):
                    return True
                cls[j].pop()
            return False
        if bt(0, 0):
            return c, [list(s) for s in cls]
    raise AssertionError


def tau_f(U, X, A, r):
    """Fractional cover number by shareable sets (exact LP via scipy, float)."""
    from scipy.optimize import linprog
    U = list(U)
    sh = []
    for m in range(1, len(U) + 1):
        for S in itertools.combinations(U, m):
            if shareable(S, X, A, r):
                sh.append(S)
    import numpy as np
    Aub = np.zeros((len(U), len(sh)))
    for j, S in enumerate(sh):
        for u in S:
            Aub[U.index(u), j] = -1
    res = linprog(np.ones(len(sh)), A_ub=Aub, b_ub=-np.ones(len(U)), bounds=(0, None), method='highs')
    return res.fun


def table_nfa(accept_strings):
    """Trie DFA (as NFA) accepting exactly the given strings."""
    nodes = {'': 0}
    delta = {}
    Fin = set()
    for w in accept_strings:
        cur = ''
        for a in w:
            nxt = cur + a
            if nxt not in nodes:
                nodes[nxt] = len(nodes)
            delta.setdefault((nodes[cur], a), set()).add(nodes[nxt])
            cur = nxt
        Fin.add(nodes[cur])
    return NFA(len(nodes), {0}, delta, Fin or {0})
