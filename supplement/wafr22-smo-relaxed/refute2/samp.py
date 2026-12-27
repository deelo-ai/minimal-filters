import random, sys
from build import rand_dfa, universal
rng = random.Random(31); gam=['a','b']; maxst=4
for r in range(4):
    m = min(rng.choice([2, 2, 3]), maxst); tries=0
    while True:
        tries+=1
        if tries>200000: print('giveup', r, m); sys.exit()
        Bs = [rand_dfa(rng.choice([1, 2, 3]), gam, rng, rng.choice([0.3, 0.5, 0.7])) for _ in range(m)]
        if sum(B['S'] for B in Bs) > maxst: continue
        u0, wit = universal(Bs, gam)
        if u0 and not any(universal([B], gam)[0] for B in Bs): break
    print(r, m, tries, Bs)
