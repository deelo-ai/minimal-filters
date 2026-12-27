"""Size of F[Q], Q = cheap power (Lemma 5.1) of a fixed source presentation P with padding
t = k*ell + ceil(log2 r) + 2, as a function of k: exact vertex and transition counts of the
explicitly built filter; plus the guaranteed log2 gap k*log2(b/a)-1 for (a,b)=(2,5).
Shows |F[Q]| = Theta(k^2) (local slope of log|F| vs log k tends to 2)."""
import math, sys
from boxlib import *
from check_slot import slot_box
P = slot_box(2, [(0,1,2),(0,1,3),(0,2,3),(1,2,3)], 3, 2)   # K4^(3), ell=2, L=2, r=3
prev = None
print(' k   ell\'  L\'   sum|M_k|  |V(F)|     |trans(F)|   size=V+T   log2-gap   slope')
for k in [1, 2, 4, 8, 16, 32, 64]:
    t = k * P.ell + math.ceil(math.log2(P.r)) + 2
    Q = cheap_power(P, k, t)
    V, V0, Y, trans = build_filter(Q)
    nv, nt = filter_size(V, trans); size = nv + nt
    sm = sum(len(N.states()) for N in Q.N)
    gap = k * math.log2(5 / 2) - 1
    slope = '' if prev is None else f'{math.log(size / prev[1]) / math.log(k / prev[0]):.2f}'
    print(f'{k:3d} {Q.ell:5d} {Q.L:4d} {sm:9d} {nv:9d} {nt:12d} {size:11d} {gap:9.1f}   {slope}', flush=True)
    prev = (k, size)
