import sys, random
from core import *
seed = int(sys.argv[1]); N = int(sys.argv[2])
rng = random.Random(seed)
ok = 0; bad = 0
for it in range(N):
    F = rand_filter(rng, n=rng.randint(2, 4), ny=rng.randint(1, 2), nc=2)
    b = brute_min(F, 3)
    s = min_sim(F, kmax=3)
    if b != s:
        bad += 1; print('MISMATCH', it, b, s, F)
    else:
        ok += 1
print('ok', ok, 'bad', bad)
