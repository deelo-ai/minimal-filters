"""C5 family and its powers; also C7 analogue. usage: python3 test_c5.py"""
import math, time
from core import h_of, tau_of, product

C5 = ['0***0', '10***', '*10**', '**10*', '***11']
# inconsistency graph check
def incons(p, q): return any(a != '*' and b != '*' and a != b for a, b in zip(p, q))
print('C5 edges', [(i, j) for i in range(5) for j in range(i + 1, 5) if incons(C5[i], C5[j])])
h1, w1 = h_of(C5, 5); t1 = tau_of(C5, 5)
print('C5 h', h1, 'tau*', round(t1, 6))
P2 = product(C5, C5)
t0 = time.time(); h2, w2 = h_of(P2, 10); t2 = tau_of(P2, 10)
print('C5xC5 h', h2, 'tau*', round(t2, 6), 'witness', w2, '%.1fs' % (time.time() - t0))
# C7 analogue: cycle of length 7 via the same chain trick
C7 = ['0*****0', '10*****', '*10****', '**10***', '***10**', '****10*', '*****11']
h7, _ = h_of(C7, 7); t7 = tau_of(C7, 7)
print('C7 h', h7, 'tau*', round(t7, 6))
P7 = product(C7, C5)
h75, _ = h_of(P7, 12); print('C7xC5 h', h75, 'h7*h5', h7 * h1, 'lower(c)', math.ceil(max(t7 * h1, h7 * t1) - 1e-9))
t0 = time.time()
P3 = product(P2, C5)
h3, _ = h_of(P3, 15, ub=24); t3 = tau_of(P3, 15)
print('C5^3 h', h3, 'tau*', round(t3, 6), 'lower tau*^2 h =', 6.25 * 3, '%.1fs' % (time.time() - t0))
