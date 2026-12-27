"""Exact min estimator via SAT (from scratch). Modes:
 'gen'  : any complete DFA
 'rev'  : D(z) permutation and D(inv z) = D(z)^{-1}   (involution-respecting permutation estimator)
"""
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from itertools import count

def solve_k(W, states, trans, C, k, mode='gen', want_model=False):
    L = len(W['delta']); N = len(states); ncol = W['ncol']
    cnt = count(1); V = lambda: next(cnt)
    T = [[[V() for _ in range(k)] for _ in range(L)] for _ in range(k)]
    O = [[V() for _ in range(ncol)] for _ in range(k)]
    R = [[V() for _ in range(N)] for _ in range(k)]
    cls = []
    top = [0]
    def exactly_one(lits):
        cls.append(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                cls.append([-lits[i], -lits[j]])
    for q in range(k):
        exactly_one(O[q])
        for z in range(L):
            exactly_one(T[q][z])
    cls.append([R[0][0]])
    for (i, z), j in trans.items():
        for q in range(k):
            for p in range(k):
                cls.append([-R[q][i], -T[q][z][p], R[p][j]])
    for i in range(N):
        for q in range(k):
            for c in range(ncol):
                if c not in C[i]:
                    cls.append([-R[q][i], -O[q][c]])
    if mode == 'rev':
        for q in range(k):
            for z in range(L):
                zi = W['inv'][z]
                for p in range(k):
                    cls.append([-T[q][z][p], T[p][zi][q]])
        for z in range(L):  # permutation: injective
            for p in range(k):
                for q1 in range(k):
                    for q2 in range(q1 + 1, k):
                        cls.append([-T[q1][z][p], -T[q2][z][p]])
    s = Solver(name='cd15', bootstrap_with=cls)
    ok = s.solve()
    model = None
    if ok and want_model:
        m = set(l for l in s.get_model() if l > 0)
        Dt = [[next(p for p in range(k) if T[q][z][p] in m) for z in range(L)] for q in range(k)]
        Dout = [next(c for c in range(ncol) if O[q][c] in m) for q in range(k)]
        model = (Dt, Dout)
    s.delete()
    return ok, model

def minimum(W, states, trans, C, mode='gen', kmax=8):
    for k in range(1, kmax + 1):
        ok, _ = solve_k(W, states, trans, C, k, mode)
        if ok:
            return k
    return None
