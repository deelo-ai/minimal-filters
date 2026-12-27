"""Attack P4 on the N1 family using sso-upper's ORIGINAL generator and my own h/tau* over ALL 2^m points
(no candidate restriction). usage: python3 test_n1_full.py SEED COUNT n maxd"""
import sys, random, itertools
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../subcube-hit/nexp'))
import subcube_nexp as G
from core import h_of, tau_of, contains

seed, cnt, n, maxd = map(int, sys.argv[1:5])
rng = random.Random(seed)
for it in range(cnt):
    inst = G.rand_inst(rng, n, maxd)
    fam = sorted(G.family_semantic(inst))
    A = 4 ** n * inst.b; K = 2 * A
    # cheat cover
    cheat = []
    for (x, y, k), a in G.addresses(inst):
        act = inst.blk(x % 2, y % 2, k)
        for w in ('110', '001', '111'):
            cheat.append(a + ''.join(w if i == act else '111' for i in range(4 * inst.b)))
    cheat_ok = all(any(contains(p, s) for s in cheat) for p in fam)
    te = G.tiling_exists(inst)
    if inst.m <= 15:
        h, _ = h_of(fam, inst.m, ub=3 * A)
        t = tau_of(fam, inst.m)
    else:
        h, _ = h_of(fam, inst.m, pts=G.candidates(inst), ub=3 * A)
        t = tau_of(fam, inst.m, pts=G.candidates(inst))
    flag = 'OK' if (cheat_ok and K - 1e-6 <= t <= h <= 1.5 * K and ((h == K) == te)) else 'VIOLATION'
    print(it, 'm', inst.m, 'd', inst.d, '|F|', len(fam), 'K', K, 'tiling', te, 'h', h, 'tau*', round(t, 4),
          'h/K', round(h / K, 4), 'tau/K', round(t / K, 4), 'cheat', cheat_ok, flag, flush=True)
