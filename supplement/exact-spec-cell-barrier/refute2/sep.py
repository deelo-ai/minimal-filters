"""Independent re-implementation (refuter #2): cells, Bad, kappa, kappa via subcube hitting,
min separating complete DFA (SAT, plus brute-force cross-check for tiny k)."""
import itertools, random, sys
from pysat.solvers import Glucose4
from pysat.card import CardEnc
from pysat.formula import IDPool

class NFA:
    def __init__(s, n, sig, tr, I, F1, F0):
        s.n, s.sig, s.tr, s.I, s.F1, s.F0 = n, sig, tr, frozenset(I), frozenset(F1), frozenset(F0)
    def step(s, S, a):
        out = set()
        for u in S: out |= s.tr.get((u, a), set())
        return frozenset(out)
    def cells(s):
        seen = {s.I}; st = [s.I]
        while st:
            S = st.pop()
            for a in range(s.sig):
                T = s.step(S, a)
                if T and T not in seen: seen.add(T); st.append(T)
        return seen
    def disjoint(s):
        return all(not (S & s.F1 and S & s.F0) for S in s.cells())
    def bad(s):
        B = set()
        for u in s.F1:
            for v in s.F0: B.add((u, v)); B.add((v, u))
        rev = {}
        for (u, a), vs in s.tr.items():
            for v in vs: rev.setdefault((v, a), set()).add(u)
        st = list(B)
        while st:
            u, v = st.pop()
            for a in range(s.sig):
                for u2 in rev.get((u, a), ()):
                    for v2 in rev.get((v, a), ()):
                        if (u2, v2) not in B:
                            B.add((u2, v2)); B.add((v2, u2)); st.append((u2, v2)); st.append((v2, u2))
        return B

def chromatic(cells, B):
    cells = list(cells); m = len(cells)
    E = [(i, j) for i in range(m) for j in range(i+1, m)
         if any((u, v) in B for u in cells[i] for v in cells[j])]
    for k in range(1, m + 1):
        S = Glucose4()
        x = lambda i, c: i * k + c + 1
        for i in range(m): S.add_clause([x(i, c) for c in range(k)])
        for i, j in E:
            for c in range(k): S.add_clause([-x(i, c), -x(j, c)])
        r = S.solve(); S.delete()
        if r: return k
    return 0

def subcube_h(cells, B, n):
    # brute force hitting number over points = independent subsets of V (all 2^n points; n small)
    cells = list(cells)
    pats = []
    for S in cells:
        bS = {v for v in range(n) if any((u, v) in B for u in S)}
        pats.append((S, bS))
    pts = []
    for mask in range(1 << n):
        U = {v for v in range(n) if mask >> v & 1}
        pts.append(frozenset(i for i, (S, bS) in enumerate(pats) if S <= U and not (bS & U)))
    pts = list({p for p in pts if p})
    m = len(cells)
    for k in range(1, m + 1):
        # SAT: choose k points
        pool = IDPool(); S = Glucose4()
        for t in range(k):
            lits = [pool.id((t, j)) for j in range(len(pts))]
            S.add_clause(lits)
            for c in CardEnc.atmost(lits, 1, vpool=pool).clauses: S.add_clause(c)
        for i in range(m):
            S.add_clause([pool.id((t, j)) for t in range(k) for j in range(len(pts)) if i in pts[j]])
        r = S.solve(); S.delete()
        if r: return k

def minsep_sat(A, k):
    pool = IDPool(); S = Glucose4()
    d = lambda i, a, j: pool.id(('d', i, a, j))
    acc = lambda i: pool.id(('acc', i))
    r = lambda i, v: pool.id(('r', i, v))
    for i in range(k):
        for a in range(A.sig):
            S.add_clause([d(i, a, j) for j in range(k)])
            for j in range(k):
                for j2 in range(j+1, k): S.add_clause([-d(i, a, j), -d(i, a, j2)])
    for v in A.I: S.add_clause([r(0, v)])
    for i in range(k):
        for (u, a), vs in A.tr.items():
            for v in vs:
                for j in range(k):
                    S.add_clause([-r(i, u), -d(i, a, j), r(j, v)])
        for v in A.F1: S.add_clause([-r(i, v), acc(i)])
        for v in A.F0: S.add_clause([-r(i, v), -acc(i)])
    res = S.solve(); S.delete(); return res

def minsep(A, lo=1):
    k = lo
    while not minsep_sat(A, k): k += 1
    return k

def brute_sep(A, k):
    # enumerate all complete DFAs with k states (tiny only)
    for delta in itertools.product(range(k), repeat=k * A.sig):
        # reachable product pairs
        seen = {(0, A.I)}; st = [(0, A.I)]
        while st:
            q, S = st.pop()
            for a in range(A.sig):
                q2 = delta[q * A.sig + a]; T = A.step(S, a)
                if T and (q2, T) not in seen: seen.add((q2, T)); st.append((q2, T))
        need = {}
        ok = True
        for q, S in seen:
            if S & A.F1: need.setdefault(q, set()).add(1)
            if S & A.F0: need.setdefault(q, set()).add(0)
        if all(len(v) < 2 for v in need.values()): return True
    return False

def rand_nfa(rng, n, sig, dens, cyclic):
    tr = {}
    for u in range(n):
        for a in range(sig):
            for v in range(n):
                if (cyclic or v > u) and rng.random() < dens:
                    tr.setdefault((u, a), set()).add(v)
    I = {0}
    rest = list(range(1, n)); rng.shuffle(rest)
    f = max(1, n // 4)
    return NFA(n, sig, tr, I, set(rest[:f]), set(rest[f:2*f]))
