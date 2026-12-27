import random, sys
from red_smo import *
rng = random.Random(4); gam=['a','b']; MAXST=3
for r in range(int(sys.argv[1])+1):
    while True:
        m = rng.choice([1, 2, 2, 3]); Bs = [rand_cdfa(rng.choice([1, 2]), gam, rng, rng.choice([0.3, 0.5, 0.7])) for _ in range(m)]
        if sum(B[0] for B in Bs) <= MAXST: break
print(Bs, union_universal(Bs, gam))
F, k, names = build(Bs, gam)
ok, fam, it = min_le(F, k)
for U in fam: print(sorted(str(names[q]) for q in U))
