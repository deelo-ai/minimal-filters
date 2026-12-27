import random, sys, time
from build import rand_dfa, pad, universal, construct
from rawsolve2 import min_le
seed, reps, maxst = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); gam = ['a', 'b']; stats = {}
for r in range(reps):
    m = 2
    while True:
        Bs = [rand_dfa(rng.choice([1, 2]), gam, rng, rng.choice([0.3, 0.5, 0.7])) for _ in range(m)]
        if sum(B['S'] for B in Bs) > maxst: continue
        if len(sys.argv) > 4 and not (universal(Bs, gam)[0] and not any(universal([B], gam)[0] for B in Bs)): continue
        break
    u0, _ = universal(Bs, gam)
    Bp = [pad(B, gam) for B in Bs]; F, k, _ = construct(Bp, gam + ['e'])
    t = time.time()
    res = tuple(min_le(F, k, c)[0] for c in ('smo', 'sso', 'det'))
    single = any(universal([B], gam)[0] for B in Bs)
    key = (u0, single) + res; stats[key] = stats.get(key, 0) + 1
    print(r, [B['S'] for B in Bs], 'univ', u0, 'some single univ', single, '(smo,sso,det)<=k', res, '%.1fs' % (time.time() - t), '' if res[1] == res[2] else '<<< B2 VIOLATED', flush=True)
print('SUMMARY (univ, single_univ, smo, sso, det):', stats)
