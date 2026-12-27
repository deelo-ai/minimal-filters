import itertools
import numpy as np
from scipy.optimize import linprog
def dist_chif(A):
    pref = sorted({w[:j] for w in A for j in range(len(w)+1)})
    def d(x, y):
        for w, b in A.items():
            if w[:len(x)] == x:
                z = w[len(x):]
                if y+z in A and A[y+z] != b: return True
        return False
    V = pref; n = len(V)
    adj = [[(i != j) and (d(V[i], V[j]) or d(V[j], V[i])) for j in range(n)] for i in range(n)]
    # maximal independent sets (Bron-Kerbosch on complement)
    MIS = []
    def bk(R, P, X):
        if not P and not X: MIS.append(R); return
        for v in list(P):
            nb = {u for u in range(n) if not adj[v][u] and u != v}
            bk(R | {v}, P & nb, X & nb); P = P - {v}; X = X | {v}
    bk(set(), set(range(n)), set())
    c = np.ones(len(MIS)); Aub = -np.array([[1.0 if v in S else 0 for S in MIS] for v in range(n)])
    r = linprog(c, A_ub=Aub, b_ub=-np.ones(n), bounds=(0, None), method='highs')
    return r.fun
