"""Covering arrays: F_2(m) = patterns with exactly 2 fixed coords. h should be CAN(2,m), tau* = 4.
usage: python3 test_ca.py MMAX"""
import sys, itertools, time
from core import h_of, tau_of
for m in range(3, int(sys.argv[1]) + 1):
    fam = []
    for i, j in itertools.combinations(range(m), 2):
        for a, b in itertools.product('01', repeat=2):
            p = ['*'] * m; p[i] = a; p[j] = b; fam.append(''.join(p))
    t0 = time.time()
    t = tau_of(fam, m)
    h, w = h_of(fam, m, ub=8)
    print('m', m, 'h', h, 'tau*', round(t, 6), '%.1fs' % (time.time() - t0), flush=True)
