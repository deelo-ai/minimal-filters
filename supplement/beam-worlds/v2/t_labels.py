import random, sys, time
from core2 import *
from labels import build
def rnd(seed, single):
    R = random.Random(seed); n = R.randint(3, 6) if single else R.randint(2, 4); Z = ['a', 'b']
    E = [(u, z, v) for u in range(n) for z in Z for v in range(n) if R.random() < (0.22 if single else 0.35)]
    if single:
        col = {v: [R.choice(['r', 'g'])] for v in range(n)}
    else:
        col = {v: R.sample(['r', 'g', 'b'], R.randint(1, 2)) for v in range(n)}
    V0 = R.sample(range(n), 1 if single else R.randint(1, 2))
    return list(range(n)), V0, E, col
s0, N, single, minmin = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] in ('single','hard'), int(sys.argv[4])
variant = sys.argv[3] == 'single'
MODES = sys.argv[5].split(',') if len(sys.argv) > 5 else ['dir4', 'und5']
bad = 0; cnt = 0; hist = {}
for i in range(N):
    V, V0, E, col = rnd(s0 * 10000 + i, single)
    F = F2(V0, E, col, ['a', 'b'])
    m = min_sim(F, 10)
    if m < minmin: continue
    for mode in MODES:
        W, meta = build(V, V0, E, col, mode, seed=i, single=variant)
        try:
            det = info_states(W, cap=2500)
        except RuntimeError:
            print('skip cap', i, mode); continue
        a = sim_ok(W, m, det); b = (m == 1) or (not sim_ok(W, m - 1, det))
        cnt += 1; hist[m] = hist.get(m, 0) + 1
        ok = a and b
        if not ok: bad += 1
        print(i, mode, 'minF', m, 'T', meta['T'], 'cross', meta['cross'], 'regions', meta['regions'],
              'info', len(det[0]), 'SAT@min', a, 'UNSAT@min-1', b, flush=True)
print('checks', cnt, 'mismatches', bad, 'hist', hist)
