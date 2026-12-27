"""Round-2 fix: itemised state count of the explicit simulators (directional D and undirected
D_und) against the corrected constant
    P* = (m+1)*2^#eps + (m+1)*2^m + 12m + 14n + 13,
at the THRESHOLD n (minimal n with T = 2^(n+1)-1 >= P*), plus the parity-determinacy invariant
used in the undirected count, plus (optionally) the exact product check of both simulators.
usage: python3 r2/count_check.py SEED N m [check]   (run from the track folder)"""
import sys, random, collections
sys.path.insert(0, '.')
from revnexp2 import *
from pfdm import check_simulator

def Pstar(m, ne, n): return (m+1)*2**ne + (m+1)*2**m + 12*m + 14*n + 13
def threshold_n(m, ne):
    n = 1
    while 2**(n+1)-1 < Pstar(m, ne, n): n += 1
    return n
def ttime(X, m):
    k = X[0]
    if k == 'T': return X[1]
    if k == 'S': return X[3] if X[2] == 'p' else m+1+X[3]
    if k == 'H': return X[2] if X[1] == 'p' else m+1+X[2]
    if k == 'Kp': return X[1]+1
    if k in ('Kt', 'kap'): return m+2+X[1]
    return None   # q, rho, F, G, U : untimed

seed, N, m = map(int, sys.argv[1:4]); check = 'check' in sys.argv[4:]
rng = random.Random(seed); bad = 0; worst = 0.0
for it in range(N):
    fam = random_family(rng, m); M = min_dfa_of(fam, m)
    W0 = build_world(M, 1); ne = len(W0['eps'])
    n = threshold_n(m, ne); T = 2**(n+1)-1
    W = build_world(M, n); h, Sigma = min_hitting(fam, m)
    Dt, Do, q0, St = build_D(W, Sigma)
    cnt = collections.Counter(X[0] if X[0] != 'S' else 'S'+X[2] for X in St)
    # itemised bounds
    lim = dict(T=(m+1)*2**ne, Sp=h*(m+1), St=h*T, Kp=m+1, Kt=n+1, kap=2*(n+1), q=2*m, rho=2*n,
               H=m+n+2, F=2*m, G=2*n, U=1)
    item_ok = all(cnt[k] <= lim[k] for k in cnt) and set(cnt) <= set(lim)
    Pd = len(St) - h*T
    # undirected
    W2 = add_parity_queries(undirected(W))
    Dt2, Do2, q02, St2 = parity_product_par(Dt, Do, q0, St, W2)
    par_ok = True
    for S in St2:
        if S[0] == 'd':
            tt = ttime(St[S[1]], m)
            if tt is not None and tt % 2 != S[2]: par_ok = False
    Pu = len(St2) - h*T
    PS = Pstar(m, ne, n)
    ok = item_ok and par_ok and Pd <= PS and Pu <= PS and T >= PS
    res = ''
    if check:
        okd, npd, _ = check_simulator(Dt, Do, q0, W['V0'], W['delta'], W['letters'], W['col'])
        oku, npu, _ = check_simulator(Dt2, Do2, q02, W2['V0'], W2['delta'], W2['letters'], W2['col'])
        ok = ok and okd and oku
        res = ' D_ok=%s(%d) Dund_ok=%s(%d)' % (okd, npd, oku, npu)
    worst = max(worst, Pu/PS)
    bad += not ok
    print('fam=%s h=%d #eps=%d n=%d T=%d P*=%d P_dir=%d P_und=%d item_ok=%s par_ok=%s%s %s' %
          (fam, h, ne, n, T, PS, Pd, Pu, item_ok, par_ok, res, '' if ok else 'BAD'), flush=True)
print('SUMMARY count seed=%d N=%d m=%d bad=%d worst P_und/P*=%.3f' % (seed, N, m, bad, worst))
