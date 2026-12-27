"""Theorem 3 check, no collapse at all: W_glob = W(F) (directional) + lobby O (self-loops on all
labels, colour C) + gate beam O -gate-> iota; start set = ALL regions."""
import sys, random
from core import *
from world2 import build_world
seed = int(sys.argv[1]); N = int(sys.argv[2])
rng = random.Random(seed)
done = 0; bad = 0; tries = 0
while done < N and tries < 400:
    tries += 1
    F = rand_filter(rng, n=rng.randint(2, 3), ny=rng.randint(1, 2), nc=2, p=rng.choice([0.2, 0.3]), single=rng.random()<0.5, nv0=1)
    mF = min_sim(F, kmax=6)
    W, ab, info = build_world(F, 'dir', False, random.Random(rng.random()))
    if info['regions'] > 60:
        continue
    lam = sorted(set(l for (l, s) in W['Y'] if s == 1))
    delta = {k: set(v) for k, v in W['delta'].items()}
    O = ('lobby',)
    for l in lam:
        delta.setdefault((O, (l, 1)), set()).add(O); delta.setdefault((O, (l, -1)), set()).add(O)
    iota = next(iter(W['V0']))
    delta.setdefault((O, ('gate', 1)), set()).add(iota); delta.setdefault((iota, ('gate', -1)), set()).add(O)
    col = dict(W['col']); col[O] = W['C']
    Vs = list(W['V']) + [O]
    G = dict(V=Vs, V0=set(Vs), Y=list(W['Y']) + [('gate', 1), ('gate', -1)], delta=delta, col=col, C=W['C'])
    try:
        g = info_graph(G, None, cap=40000)
    except RuntimeError:
        print('skip cap'); continue
    done += 1
    res = [sat_sim(G, k, None, g) for k in range(max(1, mF - 1), mF + 1)]
    ok = res[-1] and (mF == 1 or not res[0])
    bad += not ok
    print(done, 'minF', mF, 'regions', len(Vs), 'infostates', len(g[0]), 'res', res, 'OK' if ok else 'MISMATCH', flush=True)
print('bad', bad)
