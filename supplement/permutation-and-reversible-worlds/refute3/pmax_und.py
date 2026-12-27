# Check P <= P_max for the UNDIRECTED variant (README.md only argues/tests P<=P_max for directional)
import sys, random
sys.path.insert(0, '..')
from revnexp2 import *
seed, N, m, n = map(int, sys.argv[1:5])
rng = random.Random(seed); T = 2**(n+1)-1
worst = 0; viol = 0
for it in range(N):
    fam = random_family(rng, m); M = min_dfa_of(fam, m)
    W = build_world(M, n); h, Sigma = min_hitting(fam, m)
    W2 = add_parity_queries(undirected(W))
    Dt, Do, q0, St = build_D(W, Sigma)
    Dt2, Do2, q02, St2 = parity_product_par(Dt, Do, q0, St, W2)
    ne = len(W['eps'])
    Pmax = (m+1)*2**ne + 2**m*(m+1) + 6*m + 7*n + 8
    Pd = len(St) - h*T; Pu = len(St2) - h*T
    r = Pu / Pmax; worst = max(worst, r); viol += Pu > Pmax
    print(fam, 'h=%d #eps=%d Pmax=%d P_dir=%d P_und=%d ratio_und=%.2f %s' % (h, ne, Pmax, Pd, Pu, r, 'VIOL' if Pu > Pmax else ''))
print('SUMMARY violations', viol, 'of', N, 'worst ratio %.2f' % worst)
