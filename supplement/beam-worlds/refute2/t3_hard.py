import sys, random
from core import *
from world2 import build_world
seed = int(sys.argv[1]); N = int(sys.argv[2]); target = int(sys.argv[3])
rng = random.Random(seed)
done = 0; bad = 0
while done < N:
    single = rng.random() < 0.5
    F = rand_filter(rng, n=rng.randint(3, 5), ny=2, nc=3, p=rng.choice([0.15,0.25,0.35]), single=single, nv0=1 if single else None)
    mF = min_sim(F, kmax=8)
    if mF is None or mF < target:
        continue
    done += 1
    for model in ('dir', 'und'):
        for sv in ([False, True] if single else [False]):
            W, ab, info = build_world(F, model, sv, random.Random(rng.random()))
            try:
                g = info_graph(W, ab, cap=60000)
            except RuntimeError:
                print('cap'); continue
            a = sat_sim(W, mF - 1, ab, g); b = sat_sim(W, mF, ab, g)
            ok = (a is False) and (b is True)
            bad += (not ok)
            print(done, model, 'single' if sv else 'multi', 'minF', mF, 'UNSAT@min-1', not a, 'SAT@min', b, 'states', len(g[0]), 'cross', info['ncross'], 'OK' if ok else 'MISMATCH', flush=True)
print('bad', bad)
