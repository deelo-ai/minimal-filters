"""Combinatorial filters (Zhang-Shell union semantics), determinization, and an exact
SAT test for 'is there a deterministic output simulator with at most k states'.

Written from scratch for the 'robot' track.  A filter is
    Filter(V, V0, Z, E, col)
V   : list of hashable vertex names
V0  : set of initial vertices
Z   : list of observation symbols (hashable)
E   : set of triples (u, z, v)  meaning u --z--> v
col : dict v -> frozenset of colours (non-empty)
All colours: C = union of col values (or given explicitly).
"""
from collections import defaultdict, deque
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


class Filter:
    def __init__(self, V, V0, Z, E, col, C=None):
        self.V = list(V)
        self.V0 = frozenset(V0)
        self.Z = list(Z)
        self.E = set(E)
        self.col = {v: frozenset(col[v]) for v in self.V}
        self.C = frozenset(C) if C is not None else frozenset().union(*self.col.values())
        self.succ = defaultdict(lambda: defaultdict(set))
        for (u, z, v) in self.E:
            self.succ[u][z].add(v)

    def post(self, S, z):
        out = set()
        for u in S:
            out |= self.succ[u].get(z, set())
        return frozenset(out)

    def universal_wild(self):
        """vertices with all colours and a self-loop on every symbol: once such a vertex
        is in an information state it stays there forever and every output is admissible."""
        U = set()
        for v in self.V:
            if self.col[v] == self.C and all(v in self.succ[v].get(z, ()) for z in self.Z):
                U.add(v)
        return U

    def out(self, S):
        return frozenset().union(*(self.col[v] for v in S))

    def trim(self):
        """restrict to vertices reachable from V0"""
        seen = set(self.V0); dq = deque(self.V0)
        while dq:
            u = dq.popleft()
            for z, vs in self.succ[u].items():
                for v in vs:
                    if v not in seen:
                        seen.add(v); dq.append(v)
        V = [v for v in self.V if v in seen]
        E = {(u, z, v) for (u, z, v) in self.E if u in seen}
        return Filter(V, self.V0, self.Z, E, {v: self.col[v] for v in V}, self.C)


TOP = 'TOP'


def determinize(F, collapse=True, limit=10**6):
    """subset construction over reachable information states.  If collapse, every
    information state that contains a universal-wild vertex is replaced by TOP (this
    preserves the language and the admissible outputs exactly, see robot.md Lemma 2)."""
    A = {v for v in F.V if all(v in F.succ[v].get(z, ()) for z in F.Z)} if collapse else set()
    def is_top(S):
        """S contains absorbing vertices (self-loops on every symbol) whose colours cover C:
        then every extension is in the language and admits every output"""
        if not collapse:
            return False
        cov = set()
        for v in S & A:
            cov |= F.col[v]
        return cov >= F.C
    S0 = F.V0
    if is_top(S0):
        return {'states': [TOP], 'init': TOP, 'trans': {}, 'out': {TOP: F.C}}
    idx = {S0: 0}; states = [S0]; trans = {}
    dq = deque([S0])
    while dq:
        S = dq.popleft()
        for z in F.Z:
            T = F.post(S, z)
            if not T:
                continue
            if is_top(T):
                trans[(S, z)] = TOP
                continue
            if T not in idx:
                idx[T] = len(states); states.append(T); dq.append(T)
                if len(states) > limit:
                    raise RuntimeError('too many information states')
            trans[(S, z)] = T
    outs = {S: F.out(S) for S in states}
    outs[TOP] = F.C
    return {'states': states, 'init': S0, 'trans': trans, 'out': outs}


def sim_exists(F, k, det=None, solver='g4'):
    """exact: is there a deterministic filter with <= k states output simulating F?
    Encoding: t[q,z,q'] (total transition function), o[q,g] (one colour per state;
    w.l.o.g. by the normal form lemma), x[S,q] ('some string reaching info state S
    reaches q').  Sound and complete (see robot.md, Section 6)."""
    if det is None:
        det = determinize(F)
    states = [S for S in det['states'] if S != TOP]
    if not states:
        return True
    Cl = sorted(F.C, key=repr)
    Zs = sorted({z for (S, z) in det['trans']}, key=repr)
    pool = IDPool()
    t = lambda q, z, r: pool.id(('t', q, z, r))
    o = lambda q, g: pool.id(('o', q, g))
    x = lambda S, q: pool.id(('x', S, q))
    cls = []
    for q in range(k):
        for z in Zs:
            lits = [t(q, z, r) for r in range(k)]
            cls += CardEnc.equals(lits=lits, bound=1, vpool=pool, encoding=EncType.pairwise).clauses
        lits = [o(q, g) for g in Cl]
        cls += CardEnc.equals(lits=lits, bound=1, vpool=pool, encoding=EncType.pairwise).clauses
    cls.append([x(det['init'], 0)])
    for S in states:
        bad = [g for g in Cl if g not in det['out'][S]]
        for q in range(k):
            for g in bad:
                cls.append([-x(S, q), -o(q, g)])
    for (S, z), T in det['trans'].items():
        if T == TOP:
            continue
        for q in range(k):
            for r in range(k):
                cls.append([-x(S, q), -t(q, z, r), x(T, r)])
    # mild symmetry breaking: none (keeps the encoding obviously sound)
    with Solver(name=solver, bootstrap_with=cls) as s:
        return s.solve()


def min_states(F, kmax=40, det=None):
    if det is None:
        det = determinize(F)
    for k in range(1, kmax + 1):
        if sim_exists(F, k, det):
            return k
    return None


def brute_min(F, kmax=3):
    """independent brute force over all complete DFAs with <= kmax states (tiny cases only)"""
    import itertools
    det = determinize(F)
    states = [S for S in det['states'] if S != TOP]
    Zs = sorted({z for (S, z) in det['trans']}, key=repr)
    Cl = sorted(F.C, key=repr)
    for k in range(1, kmax + 1):
        for delta in itertools.product(range(k), repeat=k * len(Zs)):
            d = {(q, z): delta[q * len(Zs) + i] for q in range(k) for i, z in enumerate(Zs)}
            # product reachability
            pairs = {(det['init'], 0)}; dq = deque(pairs)
            while dq:
                S, q = dq.popleft()
                for z in Zs:
                    T = det['trans'].get((S, z))
                    if T is None or T == TOP:
                        continue
                    p = (T, d[(q, z)])
                    if p not in pairs:
                        pairs.add(p); dq.append(p)
            need = defaultdict(lambda: set(Cl))
            for S, q in pairs:
                need[q] &= set(det['out'][S])
            if all(need[q] for q in range(k)):
                return k
    return None


def incompatible(det, S1, S2):
    """exists a suffix w with S1 w, S2 w defined and disjoint admissible outputs
    (TOP never conflicts).  BFS over pairs of information states."""
    seen = {(S1, S2)}; dq = deque([(S1, S2)])
    while dq:
        A, B = dq.popleft()
        if A != TOP and B != TOP and not (det['out'][A] & det['out'][B]):
            return True
        if A == TOP or B == TOP:
            continue
        for z in det['letters'].get(A, ()):
            TA = det['trans'][(A, z)]; TB = det['trans'].get((B, z))
            if TB is None:
                continue
            p = (TA, TB)
            if p not in seen:
                seen.add(p); dq.append(p)
    return False


def add_letters(det):
    L = defaultdict(list)
    for (S, z) in det['trans']:
        L[S].append(z)
    det['letters'] = L
    return det


def greedy_clique(det, candidates):
    add_letters(det)
    K = []
    for S in candidates:
        if S in K or S == TOP:
            continue
        if all(incompatible(det, S, T) for T in K):
            K.append(S)
    return K


def sim_exists_fixed(F, k, det, fixed, solver='g4'):
    """as sim_exists, plus the (sound) symmetry breaking  x[fixed[i], i]  for a list of
    pairwise incompatible information states (any simulator sends them to distinct states;
    rename those states 0..len-1).  fixed[0] must be the initial state."""
    assert fixed and fixed[0] == det['init']
    if len(fixed) > k:
        return False
    states = [S for S in det['states'] if S != TOP]
    Cl = sorted(F.C, key=repr)
    Zs = sorted({z for (S, z) in det['trans']}, key=repr)
    pool = IDPool()
    t = lambda q, z, r: pool.id(('t', q, z, r))
    o = lambda q, g: pool.id(('o', q, g))
    x = lambda S, q: pool.id(('x', S, q))
    cls = []
    for q in range(k):
        for z in Zs:
            cls += CardEnc.equals(lits=[t(q, z, r) for r in range(k)], bound=1, vpool=pool,
                                  encoding=EncType.pairwise).clauses
        cls += CardEnc.equals(lits=[o(q, g) for g in Cl], bound=1, vpool=pool,
                              encoding=EncType.pairwise).clauses
    for i, S in enumerate(fixed):
        cls.append([x(S, i)])
    for S in states:
        bad = [g for g in Cl if g not in det['out'][S]]
        for q in range(k):
            for g in bad:
                cls.append([-x(S, q), -o(q, g)])
    for (S, z), T in det['trans'].items():
        if T == TOP:
            continue
        for q in range(k):
            for r in range(k):
                cls.append([-x(S, q), -t(q, z, r), x(T, r)])
    with Solver(name=solver, bootstrap_with=cls) as s:
        return s.solve()


def sim_model(F, k, det=None, fixed=None, solver='g4'):
    """return a deterministic simulator (delta, colour) with k states, or None"""
    if det is None:
        det = determinize(F)
    states = [S for S in det['states'] if S != TOP]
    Cl = sorted(F.C, key=repr)
    Zs = sorted(set(F.Z) | {z for (S, z) in det['trans']}, key=repr)
    pool = IDPool()
    t = lambda q, z, r: pool.id(('t', q, z, r))
    o = lambda q, g: pool.id(('o', q, g))
    x = lambda S, q: pool.id(('x', S, q))
    cls = []
    for q in range(k):
        for z in Zs:
            cls += CardEnc.equals(lits=[t(q, z, r) for r in range(k)], bound=1, vpool=pool, encoding=EncType.pairwise).clauses
        cls += CardEnc.equals(lits=[o(q, g) for g in Cl], bound=1, vpool=pool, encoding=EncType.pairwise).clauses
    cls.append([x(det['init'], 0)])
    for i, S in enumerate(fixed or []):
        cls.append([x(S, i)])
    for S in states:
        for q in range(k):
            for g in Cl:
                if g not in det['out'][S]:
                    cls.append([-x(S, q), -o(q, g)])
    for (S, z), T in det['trans'].items():
        if T == TOP:
            continue
        for q in range(k):
            for r in range(k):
                cls.append([-x(S, q), -t(q, z, r), x(T, r)])
    with Solver(name=solver, bootstrap_with=cls) as s:
        if not s.solve():
            return None
        M = set(l for l in s.get_model() if l > 0)
    delta = {(q, z): r for q in range(k) for z in Zs for r in range(k) if t(q, z, r) in M}
    colour = {q: g for q in range(k) for g in Cl if o(q, g) in M}
    return {'k': k, 'delta': delta, 'colour': colour}


def check_simulates(D, F, det=None):
    """exact check that the deterministic filter D (complete over the letters it has,
    initial state 0, missing letters = self-loops) output simulates F: product BFS."""
    if det is None:
        det = determinize(F)
    start = (det['init'], 0); seen = {start}; dq = deque([start]); bad = 0
    while dq:
        S, q = dq.popleft()
        if S == TOP:
            continue
        if D['colour'][q] not in det['out'][S]:
            return False
        for z in det['letters'][S] if 'letters' in det else [zz for (SS, zz) in det['trans'] if SS == S]:
            T = det['trans'][(S, z)]
            r = D['delta'].get((q, z), q)
            if (T, r) not in seen:
                seen.add((T, r)); dq.append((T, r))
    return True
