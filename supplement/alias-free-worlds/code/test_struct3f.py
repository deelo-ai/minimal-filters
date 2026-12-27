"""Stress test: larger worlds, permutation-heavy letters (large holonomy groups), D = optimal (SAT)
plus mutants; structural refuter vs exhaustive BFS."""
import sys, random
from world import *
from satmin import solve_k
from structref import refute
from test_structref import oneway_world
seed, N, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = random.Random(seed)
stats = {'agree': 0, 'mismatch': 0, 'refuted': 0, 'sim': 0, 'worlds': 0, 'maxinfo': 0}
for it in range(N):
    n = rng.randint(6, 11)
    dens = rng.choice([.85, .95, 1.0])
    if mode == 'rev':
        W = random_world(rng, n, rng.randint(1, 3), rng.randint(0, 1), dens, rng.choice([2, 3]), rng.randint(2, min(6, n)), multicol=0.15)
    else:
        W = oneway_world(rng, n, rng.randint(2, 3), dens, rng.choice([2, 3]), rng.randint(2, min(6, n)))
    st, tr, C = info_automaton(W)
    if len(st) > 400: continue
    D = None
    for k in range(1, 6):
        ok, mdl = solve_k(W, st, tr, C, k, 'gen', True)
        if ok: D = mdl; break
    if D is None: continue
    if stats['worlds'] % 10 == 0: print('progress', stats, flush=True)
    stats['worlds'] += 1; stats['maxinfo'] = max(stats['maxinfo'], len(st))
    Dt, Dout = D; L = len(W['delta']); k = len(Dt)
    cands = [(Dt, Dout)]
    for _ in range(5):
        Dt2 = [row[:] for row in Dt]; Do2 = Dout[:]
        for _ in range(rng.randint(1, 2)):
            q = rng.randrange(k); z = rng.randrange(L); Dt2[q][z] = rng.randrange(k)
        cands.append((Dt2, Do2))
    for Dt2, Do2 in cands:
        ok, _ = check_sim(W, Dt2, Do2)
        r = refute(W, Dt2, Do2)
        if r == (not ok): stats['agree'] += 1
        else:
            stats["mismatch"] += 1; print("MISMATCH", ok, r, W, Dt2, Do2, flush=True)
        stats['refuted' if not ok else 'sim'] += 1
print(mode, seed, N, stats, flush=True)
