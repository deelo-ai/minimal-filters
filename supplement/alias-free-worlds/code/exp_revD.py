import sys, random
from world import *
from satmin import *
seed, N = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
hist = {}; nbad = 0
for it in range(N):
    n = rng.randint(3, 8)
    W = random_world(rng, n, rng.randint(1, 2), rng.randint(0, 1), rng.choice([0.6, 0.8, 0.9]), rng.choice([2, 3]), rng.randint(1, min(4, n)))
    check_rev(W)
    st, tr, C = info_automaton(W)
    if len(st) > 300: continue
    g = minimum(W, st, tr, C, 'gen', 8)
    r = minimum(W, st, tr, C, 'rev', 10)
    if g is not None:
        ok, mdl = solve_k(W, st, tr, C, g, 'gen', True)
        assert check_sim(W, *mdl)[0]
    key = (g, r); hist[key] = hist.get(key, 0) + 1
    if r != g:
        nbad += 1
        if nbad <= 3: print('GAP', it, 'gen', g, 'rev', r, 'n', n, 'info', len(st), W)
print('hist (gen,rev):', sorted(hist.items(), key=str)); print('gaps', nbad)
