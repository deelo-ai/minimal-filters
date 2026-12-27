"""random deterministic partial single-output filters (automatically SSO): search for gaps.
usage: python3 conj_det.py SEED COUNT"""
import sys, random, json
from core import *
from conj import analyse
seed, cnt = map(int, sys.argv[1:3])
rng = random.Random(seed); stats = {}; done = 0
while done < cnt:
    n = rng.randint(4, 9); Y = ['a', 'b', 'c'][:rng.choice([2, 3])]
    p = rng.choice([0.4, 0.6, 0.8])
    delta = {(v, y): [rng.randrange(n)] for v in range(n) for y in Y if rng.random() < p}
    col = [rng.randrange(rng.choice([2, 3])) for _ in range(n)]
    F = Filter(n, Y, delta, col, [0])
    order, _ = cells(F)
    if len(order) < 4: continue
    r = analyse(F); done += 1
    assert r['min'] == r['cover']
    for key in ['omega', 'chi', 'quot', 'mis']:
        if r[key] != r['min']:
            stats[key] = stats.get(key, 0) + 1
            if stats[key] <= 2:
                print('GAP', key, r, json.dumps({'n': F.n, 'Y': F.Y, 'd': {f"{k[0]},{k[1]}": sorted(v) for k, v in F.d.items()}, 'col': F.col}), flush=True)
print('seed', seed, 'instances', done, 'gaps', stats)
