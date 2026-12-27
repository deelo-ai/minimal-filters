"""Cell covers vs closed covers for DISJOINT-SEP (from scratch).

Instance: one NFA (states 0..n-1, alphabet 0..s-1, trans[(q,a)] = set of q'), initial set I,
disjoint final sets F1 (accept) and F0 (reject), with L(F1) and L(F0) disjoint.
  cells      : nonempty subsets delta(I,w) over all words w           (subset construction)
  Bad        : least backward-closed symmetric relation containing F1xF0 u F0xF1
  kappa      : least number of Bad-independent sets covering every cell
               = chromatic number of the cell-conflict graph (Helly)  = h(Pat)
  kappa_f    : fractional version (LP over maximal independent sets of Bad restricted to R)
  minsep     : least number of states of a complete DFA accepting L(F1), rejecting L(F0)
"""
import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

class Inst:
    def __init__(self, n, s, trans, I, F1, F0):
        self.n, self.s = n, s
        self.trans = {k: frozenset(v) for k, v in trans.items() if v}
        self.I, self.F1, self.F0 = frozenset(I), frozenset(F1), frozenset(F0)
        assert not (self.F1 & self.F0)

    def step(self, S, a):
        out = set()
        for q in S:
            out |= self.trans.get((q, a), frozenset())
        return frozenset(out)

    def cells(self):
        seen = {self.I}
        stack = [self.I]
        while stack:
            S = stack.pop()
            for a in range(self.s):
                T = self.step(S, a)
                if T and T not in seen:
                    seen.add(T); stack.append(T)
        return seen

    def languages_disjoint(self):
        # a cell containing an F1 and an F0 state means a word in both languages
        for S in self.cells():
            if (S & self.F1) and (S & self.F0):
                return False
        return True

    def bad(self):
        n = self.n
        B = set()
        for p in self.F1:
            for q in self.F0:
                B.add((p, q)); B.add((q, p))
        # backward closure: (p,q) bad if p-a->p', q-a->q', (p',q') bad
        pred = {}
        for (q, a), T in self.trans.items():
            for t in T:
                pred.setdefault((t, a), set()).add(q)
        stack = list(B)
        while stack:
            (p2, q2) = stack.pop()
            for a in range(self.s):
                for p in pred.get((p2, a), ()):
                    for q in pred.get((q2, a), ()):
                        if (p, q) not in B:
                            B.add((p, q)); B.add((q, p))
                            stack.append((p, q))
        return B

    def reach_states(self):
        R = set()
        for S in self.cells():
            R |= S
        return R

def conflict_graph(cells, B):
    cells = list(cells)
    idx = {c: i for i, c in enumerate(cells)}
    E = []
    for i in range(len(cells)):
        for j in range(i + 1, len(cells)):
            Si, Sj = cells[i], cells[j]
            if any((p, q) in B for p in Si for q in Sj):
                E.append((i, j))
    # self-conflict would mean a non-independent cell (impossible for disjoint languages)
    for c in cells:
        assert not any((p, q) in B for p in c for q in c), "cell not independent"
    return cells, E

def chromatic(nv, E, ub=None):
    """exact chromatic number by SAT, increasing k"""
    if nv == 0:
        return 0
    k = 1
    while True:
        pool = IDPool()
        x = lambda v, c: pool.id(('x', v, c))
        with Cadical153() as S:
            for v in range(nv):
                S.add_clause([x(v, c) for c in range(k)])
            for (u, v) in E:
                for c in range(k):
                    S.add_clause([-x(u, c), -x(v, c)])
            # symmetry: vertex 0 gets colour 0
            S.add_clause([x(0, 0)])
            if S.solve():
                return k
        k += 1

def maximal_independent_sets(R, B):
    R = sorted(R)
    adj = {v: set(u for u in R if (u, v) in B and u != v) for v in R}
    out = []
    def bk(Rs, P, X):
        if not P and not X:
            out.append(frozenset(Rs)); return
        for v in list(P):
            bk(Rs | {v}, P & (set(R) - adj[v] - {v}) , X & (set(R) - adj[v] - {v}))
            P = P - {v}; X = X | {v}
    bk(set(), set(R), set())
    return out

def kappa_f(cells, B, R):
    """fractional cell cover number: min sum y_U over maximal independent U, each cell inside some U
    weighted >= 1.  (Restricting to maximal sets loses nothing.)"""
    from scipy.optimize import linprog
    import numpy as np
    mis = maximal_independent_sets(R, B)
    cells = list(cells)
    A = np.zeros((len(cells), len(mis)))
    for i, c in enumerate(cells):
        for j, U in enumerate(mis):
            if c <= U:
                A[i, j] = 1.0
    res = linprog(np.ones(len(mis)), A_ub=-A, b_ub=-np.ones(len(cells)), bounds=(0, None), method='highs')
    assert res.status == 0
    return res.fun, len(mis)

def sep_dfa_exists(inst, k, B=None):
    """complete DFA with k states accepting L(F1) and rejecting L(F0)?  reachable-pair encoding."""
    pool = IDPool()
    r = lambda q, i: pool.id(('r', q, i))
    d = lambda i, a, j: pool.id(('d', i, a, j))
    acc = lambda i: pool.id(('acc', i))
    S = Cadical153()
    for i in range(k):
        for a in range(inst.s):
            S.add_clause([d(i, a, j) for j in range(k)])
            for j in range(k):
                for j2 in range(j + 1, k):
                    S.add_clause([-d(i, a, j), -d(i, a, j2)])
    for q in inst.I:
        S.add_clause([r(q, 0)])
    for (q, a), T in inst.trans.items():
        for t in T:
            for i in range(k):
                for j in range(k):
                    S.add_clause([-r(q, i), -d(i, a, j), r(t, j)])
    for i in range(k):
        for f in inst.F1:
            S.add_clause([-r(f, i), acc(i)])
        for f in inst.F0:
            S.add_clause([-r(f, i), -acc(i)])
    # symmetry breaking (BFS-order lite): transitions from state 0 on letter 0 go to 0 or 1
    ok = S.solve()
    model = S.get_model() if ok else None
    S.delete()
    return ok

def minsep(inst, lo=1, hi=64):
    k = max(1, lo)
    while k <= hi:
        if sep_dfa_exists(inst, k):
            return k
        k += 1
    return None

def analyse(inst, want_f=True):
    C = inst.cells()
    B = inst.bad()
    cells, E = conflict_graph(C, B)
    kap = chromatic(len(cells), E)
    res = {'cells': len(cells), 'kappa': kap}
    if want_f:
        R = inst.reach_states()
        kf, nmis = kappa_f(cells, B, R)
        res['kappa_f'] = kf; res['mis'] = nmis
    res['minsep'] = minsep(inst, lo=kap)
    return res
