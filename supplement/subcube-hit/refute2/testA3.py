import random
from lib import *
src = open('testA.py').read().split('for m in (1,2,3):')[0]; exec(src)
src = open('testC.py').read(); exec(src.split('seed, cnt')[0])
rng = random.Random(5); ok = 0
for it in range(300):
    nv = rng.randint(3, 8); Y = ['a', 'b', 'c'][:rng.randint(1, 3)]
    E, V0 = rand_nfa(rng, nv, Y, rng.choice([0.15, 0.25, 0.4]))
    F = Filt(nv, Y, E, [0] * nv, V0); order, tr = det(F); f = comps(nv, order); R = reach(order)
    cmap = {}; col = [cmap.setdefault(f(v), rng.randrange(3)) for v in range(nv)]
    F = Filt(nv, Y, E, col, V0); order, tr = det(F)
    bad = badrel(F); M = mis(R, bad)
    for S in M:
        for y in Y:
            D = F.step(S, y)
            assert (not D) or any(D <= S2 for S2 in M)
    mn = minimize(F)
    assert mn <= len(M) <= 3 ** (len(R) / 3) + 1e-9
    ok += 1
print('Theorem A: MIS family closed and min <= #MIS <= 3^(|R|/3) on', ok, 'random SSO filters')
