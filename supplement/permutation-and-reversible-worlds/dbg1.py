import random, itertools
from revnexp import *
rng = random.Random(22)
m=3
for it in range(60):
    fam = random_family(rng, m); M = min_dfa_of(fam, m)
    W = build_world(M, 1); h, Sigma = min_hitting(fam, m)
    try:
        build_D(W, Sigma)
    except AssertionError as e:
        print(fam, Sigma, e); break
print(M.layers, M.delta)
