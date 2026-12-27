import sys, random, time
from core import *
from world2 import build_world
seed = int(sys.argv[1]); N = int(sys.argv[2]); nocollapse = len(sys.argv) > 3 and sys.argv[3] == 'nc'
rng = random.Random(seed)
stats = {}
bad = 0
for it in range(N):
    single = rng.random() < 0.35
    F = rand_filter(rng, n=rng.randint(2, 4), ny=rng.randint(1, 2), nc=rng.randint(2, 3), single=single,
                    nv0=1 if single else None)
    if single:
        # equal colours on initial vertices automatically (one initial)
        pass
    mF = min_sim(F, kmax=8)
    for model in ('dir', 'und'):
        for sv in ([False, True] if single else [False]):
            W, ab, info = build_world(F, model, sv, random.Random(rng.random()))
            try:
                g = info_graph(W, None if nocollapse else ab, cap=60000)
            except RuntimeError:
                print(it, model, sv, 'cap'); continue
            lo = max(1, mF - 1)
            res = []
            for k in range(lo, mF + 1):
                res.append(sat_sim(W, k, None if nocollapse else ab, g))
            okk = (res[-1] is True) and (mF == 1 or res[0] is False)
            key = (model, sv)
            stats[key] = stats.get(key, 0) + 1
            print(it, model, 'single' if sv else 'multi', 'minF', mF, 'res', res, 'states', len(g[0]),
                  'cross', info['ncross'], 'T', info['T'], 'OK' if okk else 'MISMATCH', flush=True)
            if not okk:
                bad += 1
                # find actual min(W)
                print('  actual minW', min_sim(W, None if nocollapse else ab, kmax=mF + 4))
                print('  F=', F)
print('stats', stats, 'bad', bad)
