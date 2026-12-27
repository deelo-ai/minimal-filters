"""Integrality gaps h/tau* for two DFA-presented families: shift family S(m) = {1 at i, 0 at j, i<j}
and half-strength covering-array family F_t(2t). From scratch (exact SAT for h, HiGHS LP for tau*)."""
import sys, itertools, math
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../exact-spec-gap-transfer/code'))
from hit import h_exact, tau_star
def shift(m):
    out = []
    for i in range(m):
        for j in range(i + 1, m):
            p = ['*'] * m; p[i] = '1'; p[j] = '0'; out.append(''.join(p))
    return out
def ft(t, m):
    out = []
    for S in itertools.combinations(range(m), t):
        for v in itertools.product('01', repeat=t):
            p = ['*'] * m
            for i, b in zip(S, v): p[i] = b
            out.append(''.join(p))
    return out
which = sys.argv[1]
if which == 'shift':
    for m in range(2, int(sys.argv[2]) + 1):
        F = shift(m); h = h_exact(F); ts = tau_star(F)
        print(f'shift m={m} h={h} ceil(log2 m)={math.ceil(math.log2(m))} tau*={ts:.4f} ratio={h/ts:.3f}', flush=True)
else:
    for t in range(1, int(sys.argv[2]) + 1):
        F = ft(t, 2 * t); h = h_exact(F); ts = tau_star(F)
        print(f'F_t(2t) t={t} m={2*t} |F|={len(F)} h={h} tau*={ts:.4f} ratio={h/ts:.3f}', flush=True)
