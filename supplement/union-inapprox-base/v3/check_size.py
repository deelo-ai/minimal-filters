"""Size accounting for the cheap power (README.md Lemma 5.1) and the exponent-1/2 statements.
For a fixed source presentation P and growing k, with padding t = k*ell + ceil(log2 r) + 2:
 (1) every NFA of Q = cheap_power(P,k,t) has at most
       Bk = (k-1)ell+1 + k*ell*|Q| + (k-1)|Q| + k*lam*|Q| + (L+1)|Q| + t + lam + 2   states;
 (2) |V(F[Q])| equals the exact count of open2 Lemma 3.6 (computed from the actual NFAs);
 (3) beta(Q) >= alpha(Q);
 (4) barrier: ell_Q^2 < |V(F[Q])|, so any ratio realisable on F[Q] (<= 2^ell_Q) is < 2^sqrt|V|;
 (5) the guaranteed log2-gap  g(k) = k*log2(b/a) - 1 (a=2,b=8)  versus sqrt(|F[Q]|) (size = V+T):
     the quotient g/sqrt(size) must stay bounded below as k grows (Theta(1/sqrt(log k)) at worst).
Usage: python3 check_size.py"""
import math, sys
sys.path.insert(0, '../v2')
from boxlib import *
from check_slot import slot_box
cases = {'K4^(3)': slot_box(2, [(0,1,2),(0,1,3),(0,2,3),(1,2,3)], 3, 2),
         'K3+pendant': slot_box(2, [(0,1),(1,2),(0,2),(2,3)], 2, 2)}
ok = True
for name, P in cases.items():
    Qmax = max(len(N.states()) for N in P.N)
    print(f'== {name}: ell={P.ell} L={P.L} r={P.r} max|Q_k|={Qmax} |P|={P.size()}')
    print('    k  ell_Q  L_Q  max|Q\'|   bound   |V(F)|  formula  |T(F)|   size   ell_Q^2  g(k)  g/sqrt(size)')
    for k in [1, 2, 4, 8, 16]:
        t = k * P.ell + math.ceil(math.log2(P.r)) + 2
        lam = max(0, (k - 1).bit_length())
        Q = cheap_power(P, k, t)
        Bk = (k-1)*P.ell + 1 + k*P.ell*Qmax + (k-1)*Qmax + k*lam*Qmax + (P.L+1)*Qmax + t + lam + 2
        mq = max(len(N.states()) for N in Q.N)
        V, V0, Y, trans = build_filter(Q)
        nv, nt = filter_size(V, trans)
        l, L, r = Q.ell, Q.L, Q.r
        formula = (l+1) + l*(l+1) + L + L*(L-1) + 2 + r + (l+1+2*L)*sum(len(N.states()) for N in Q.N)
        alpha = 2**(l+1) + 1 + r; beta = 2**L - 1
        g = k * math.log2(8/2) - 1; size = nv + nt
        c1 = mq <= Bk; c2 = nv == formula; c3 = beta >= alpha; c4 = l*l < nv
        del V, trans, Q
        ok &= c1 and c2 and c3 and c4
        print(f'{k:5d} {l:5d} {L:4d} {mq:8d} {Bk:7d} {nv:8d} {formula:8d} {nt:8d} {size:8d} {l*l:7d} {g:6.0f} {g/math.sqrt(size):8.4f}'
              + ('' if (c1 and c2 and c3 and c4) else '  FAIL'), flush=True)
print('ALL OK' if ok else 'FAILED')
