# random binary samples, words of length <= L, free D_2: test sep(A)^2-1 states
import random, sys, time
from msep import *
from distf import dist_chif
seed, N, L = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); res = {}; res2 = {}
for it in range(N):
    A = {}
    for _ in range(rng.randint(3, 8)):
        w = tuple(rng.randrange(2) for _ in range(rng.randint(1, L)))
        A[w] = rng.random() < .5
    if True not in A.values() or False not in A.values(): continue
    s, _ = minsep(plain(A), [0, 1], [0])
    if s < 3: res[(s,)] = res.get((s,), 0)+1; continue
    t = time.time()
    P = freepow(A, 2, 2)
    ok, d = solve(P, s*s-1, [0,1,2,3], [0,1])
    if ok: assert check(P, d); print('COUNTEREXAMPLE', A, s, flush=True)
    key = (s, 'lt' if ok else 'eq'); res[key] = res.get(key, 0)+1
    cf = dist_chif(A); key2 = (s, round(cf,2), 'lt' if ok else 'eq'); res2[key2] = res2.get(key2, 0)+1
    print(it, s, round(cf,2), 'lt' if ok else 'eq', '%.0fs' % (time.time()-t), flush=True)
print('seed', seed, 'L', L, res, res2, flush=True)
