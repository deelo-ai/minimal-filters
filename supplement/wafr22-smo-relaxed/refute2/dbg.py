import random, sys, time
from build import rand_dfa, pad, universal, construct
import rawsolve
seed, idx = 1, 3
rng = random.Random(seed); gam = ['a', 'b']
for r in range(idx+1):
    m = rng.choice([1, 2, 2, 3])
    while True:
        Bs = [rand_dfa(rng.choice([1, 2, 3]), gam, rng, rng.choice([0.3, 0.5, 0.7])) for _ in range(m)]
        if sum(B['S'] for B in Bs) <= 2: break
print(Bs, universal(Bs, gam))
Bp = [pad(B, gam) for B in Bs]; F, k, names = construct(Bp, gam + ['e'])
print('n', F[0], 'k', k, 'letters', len(F[4]))
t=time.time()
try:
    print(rawsolve.min_le_raw(F, k, maxit=int(sys.argv[1]))[0], time.time()-t)
except Exception as e: print(e, time.time()-t)
