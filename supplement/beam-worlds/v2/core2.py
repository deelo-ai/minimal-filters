"""Independent minimal-simulator solver (deepening pass, track robot).
Filter = (V, V0, letters, trans dict (u,z)->set, col dict v->frozenset).
Union semantics.  min_sim(F) = least k such that a deterministic k-state filter
output-simulates F.  Exact via SAT on (simulator state, information state) pairs."""
from collections import deque, defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
import itertools

class F2:
    def __init__(self, V0, edges, col, letters=None):
        self.succ = defaultdict(set)
        for (u, z, v) in edges:
            self.succ[(u, z)].add(v)
        self.col = {v: frozenset(c) for v, c in col.items()}
        self.V0 = frozenset(V0)
        self.letters = sorted(letters if letters is not None else {z for (_, z, _) in edges}, key=repr)
        self.C = frozenset().union(*self.col.values())
    def post(self, S, z):
        out = set()
        for u in S:
            out |= self.succ.get((u, z), set())
        return frozenset(out)
    def out(self, S):
        return frozenset().union(*(self.col[v] for v in S)) if S else frozenset()

def info_states(F, cap=200000, collapse=True):
    """reachable nonempty information states; states containing absorbing vertices
    (self-loop on every letter) whose colours cover C are collapsed to 'TOP'."""
    absorb = {v for v in F.col if all(v in F.succ.get((v, z), ()) for z in F.letters)}
    def top(S):
        if not collapse: return False
        c = set()
        for v in S & absorb: c |= F.col[v]
        return c >= F.C
    S0 = F.V0
    if top(S0): return ['TOP'], {}, 'TOP'
    seen = {S0}; order = [S0]; dq = deque([S0]); tr = {}
    while dq:
        S = dq.popleft()
        for z in F.letters:
            T = F.post(S, z)
            if not T: continue
            if top(T):
                tr[(S, z)] = 'TOP'; continue
            tr[(S, z)] = T
            if T not in seen:
                seen.add(T); order.append(T); dq.append(T)
                if len(order) > cap: raise RuntimeError('cap')
    return order, tr, S0

def sim_ok(F, k, det=None):
    order, tr, S0 = det or info_states(F)
    if S0 == 'TOP': return True
    Cs = sorted(F.C, key=repr)
    pool = IDPool(); cl = []
    X = lambda S, q: pool.id(('x', S, q))
    D = lambda q, z, r: pool.id(('d', q, z, r))
    O = lambda q, c: pool.id(('o', q, c))
    zs = sorted({z for (_, z) in tr}, key=repr)
    for q in range(k):
        for z in zs:
            cl.append([D(q, z, r) for r in range(k)])
            for r1, r2 in itertools.combinations(range(k), 2):
                cl.append([-D(q, z, r1), -D(q, z, r2)])
        cl.append([O(q, c) for c in Cs])
    cl.append([X(S0, 0)])
    for S in order:
        if S == 'TOP': continue
        ok = F.out(S)
        for q in range(k):
            for c in Cs:
                if c not in ok: cl.append([-X(S, q), -O(q, c)])
    for (S, z), T in tr.items():
        if T == 'TOP': continue
        for q in range(k):
            for r in range(k):
                cl.append([-X(S, q), -D(q, z, r), X(T, r)])
    with Solver(name='g4', bootstrap_with=cl) as s:
        return s.solve()

def min_sim(F, kmax=60, det=None):
    det = det or info_states(F)
    for k in range(1, kmax + 1):
        if sim_ok(F, k, det): return k
    return None

def brute_min(F, kmax=3):
    """all complete DFAs over the letters used, <= kmax states, one colour per state"""
    order, tr, S0 = info_states(F)
    if S0 == 'TOP': return 1
    zs = sorted({z for (_, z) in tr}, key=repr); Cs = sorted(F.C, key=repr)
    for k in range(1, kmax + 1):
        for delta in itertools.product(range(k), repeat=k * len(zs)):
            # reachable pairs
            pairs = {(S0, 0)}; dq = deque(pairs); okk = True
            reach = defaultdict(set)
            while dq:
                S, q = dq.popleft(); reach[q].add(S)
                for i, z in enumerate(zs):
                    T = tr.get((S, z))
                    if T is None or T == 'TOP': continue
                    r = delta[q * len(zs) + i]
                    if (T, r) not in pairs:
                        pairs.add((T, r)); dq.append((T, r))
            for q in range(k):
                if reach[q]:
                    inter = set(Cs)
                    for S in reach[q]: inter &= F.out(S)
                    if not inter: okk = False; break
            if okk: return k
    return None

def k1(F, det=None):
    """min<=1 directly: some colour in every reachable info state"""
    order, tr, S0 = det or info_states(F)
    inter = set(F.C)
    for S in order:
        if S != 'TOP': inter &= F.out(S)
    return bool(inter)

def incompatible_pairs(F, det):
    """S,T incompatible iff some u keeps both nonempty with disjoint output sets.
    Backward fixpoint on pairs of info states (TOP is compatible with everything)."""
    order, tr, S0 = det
    St = [S for S in order if S != 'TOP']
    zs = sorted({z for (_, z) in tr}, key=repr)
    pre = defaultdict(list)
    for (S, z), T in tr.items():
        if T != 'TOP': pre[(T, z)].append(S)
    bad = set(); dq = deque()
    for i, S in enumerate(St):
        for T in St[i:]:
            if not (F.out(S) & F.out(T)):
                bad.add((S, T)); bad.add((T, S)); dq.append((S, T))
    while dq:
        S, T = dq.popleft()
        for z in zs:
            for S1 in pre.get((S, z), ()):
                for T1 in pre.get((T, z), ()):
                    if (S1, T1) not in bad:
                        bad.add((S1, T1)); bad.add((T1, S1)); dq.append((S1, T1))
    return bad

def greedy_clique(F, det, reps=30, seed=1):
    import random
    order, tr, S0 = det
    bad = incompatible_pairs(F, det)
    St = [S for S in order if S not in ('TOP', S0)]
    best = [S0]; R = random.Random(seed)
    for _ in range(reps):
        R.shuffle(St); cl = [S0]
        for S in St:
            if all((S, T) in bad for T in cl): cl.append(S)
        if len(cl) > len(best): best = cl
    return best

def sim_ok_fixed(F, k, det, clique):
    """as sim_ok, plus unit clauses x[clique_i, i] (sound: pairwise incompatible states
    are reached at pairwise distinct simulator states; rename)."""
    if len(clique) > k: return False
    order, tr, S0 = det
    Cs = sorted(F.C, key=repr)
    pool = IDPool(); cl = []
    X = lambda S, q: pool.id(('x', S, q))
    D = lambda q, z, r: pool.id(('d', q, z, r))
    O = lambda q, c: pool.id(('o', q, c))
    zs = sorted({z for (_, z) in tr}, key=repr)
    for q in range(k):
        for z in zs:
            cl.append([D(q, z, r) for r in range(k)])
            for r1, r2 in itertools.combinations(range(k), 2):
                cl.append([-D(q, z, r1), -D(q, z, r2)])
        cl.append([O(q, c) for c in Cs])
    for i, S in enumerate(clique): cl.append([X(S, i)])
    for S in order:
        if S == 'TOP': continue
        ok = F.out(S)
        for q in range(k):
            for c in Cs:
                if c not in ok: cl.append([-X(S, q), -O(q, c)])
    for (S, z), T in tr.items():
        if T == 'TOP': continue
        for q in range(k):
            for r in range(k):
                cl.append([-X(S, q), -D(q, z, r), X(T, r)])
    with Solver(name='g4', bootstrap_with=cl) as s:
        return s.solve()
