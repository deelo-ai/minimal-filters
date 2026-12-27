"""P_dir, P_und vs P* for fixed families and growing n (count only).  python3 r2/scale_n.py"""
import sys; sys.path.insert(0, '.')
from revnexp2 import *
def Pstar(m, ne, n): return (m+1)*2**ne + (m+1)*2**m + 12*m + 14*n + 13
for fam, m in [(['*'],1), (['0','1'],1), (['*0','0*','1*'],2), (['01','11'],2)]:
    M = min_dfa_of(fam, m); h, Sig = min_hitting(fam, m)
    for n in range(1, 15):
        W = build_world(M, n); T = 2**(n+1)-1; ne = len(W['eps'])
        Dt, Do, q0, St = build_D(W, Sig)
        W2 = add_parity_queries(undirected(W))
        St2 = parity_product_par(Dt, Do, q0, St, W2)[3]
        Pd, Pu, PS = len(St)-h*T, len(St2)-h*T, Pstar(m, ne, n)
        print(fam, 'n=%d T=%d P*=%d P_dir=%d P_und=%d %s %s' % (n, T, PS, Pd, Pu, 'ok' if max(Pd,Pu) <= PS else 'VIOL', 'T>=P*' if T >= PS else ''), flush=True)
