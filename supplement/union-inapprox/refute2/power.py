import itertools, random, sys
import numpy as np
from scipy.optimize import linprog
from r2 import power_table, tau_sat
def shareable_sets(U, X, A, r):
    n = len(U); res = []
    idx = {u: i for i, u in enumerate(U)}
    for mask in range(1, 1 << n):
        S = [U[i] for i in range(n) if mask >> i & 1]
        if all(set.intersection(*[set(A[(u, x)]) for u in S]) for x in X):
            res.append(mask)
    # keep maximal
    rs = set(res)
    mx = [m for m in res if not any(((m >> i) & 1) == 0 and (m | (1 << i)) in rs for i in range(n))]
    return res, mx
def tau_f(U, X, A, r):
    _, mx = shareable_sets(U, X, A, r)
    n = len(U)
    M = np.array([[1 if (m >> i) & 1 else 0 for m in mx] for i in range(n)])
    res = linprog(np.ones(len(mx)), A_ub=-M, b_ub=-np.ones(n), bounds=(0, None), method='highs')
    return res.fun
seed, n = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed)
bad = 0; strict = 0
for t in range(n):
    l, L, r = rnd.choice([(1,2,3),(2,1,3),(2,1,4),(1,3,3),(2,2,3)])
    U = [''.join(p) for p in itertools.product('01', repeat=l)]
    X = [''.join(p) for p in itertools.product('01', repeat=L)]
    A = {}
    for u in U:
        for x in X:
            s = rnd.randint(1, r-1)
            A[(u, x)] = frozenset(rnd.sample(range(r), s))
    tf = tau_f(U, X, A, r); tau = tau_sat(U, X, A, r)[0]
    for k in (2, 3) if l == 1 else (2,):
        Uk, Xk, Ak = power_table(U, X, A, k, r)
        if len(Uk) > 16: continue
        tfk = tau_f(Uk, Xk, Ak, r); tk = tau_sat(Uk, Xk, Ak, r)[0]
        ok = abs(tfk - tf**k) < 1e-6 and tau <= tk <= tau**k and tk >= tf**k - 1e-6
        if tk < tau**k: strict += 1
        print(t, l, L, r, k, 'tau', tau, 'tau_f %.4f' % tf, 'tau_k', tk, 'tau_f_k %.4f' % tfk, 'tau_f^k %.4f' % tf**k, 'OK' if ok else 'BAD')
        bad += not ok
print('bad', bad, 'strict tau_k<tau^k', strict)
