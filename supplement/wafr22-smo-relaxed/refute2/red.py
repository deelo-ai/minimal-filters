import random, sys, time
from build import rand_dfa, pad, universal, construct
from rawsolve import min_le_raw
seed, reps, mode, maxst = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
filt = sys.argv[5] if len(sys.argv) > 5 else 'any'; minw = int(sys.argv[6]) if len(sys.argv) > 6 else 2
rng = random.Random(seed); gam = ['a', 'b']; stats = {}
for r in range(reps):
    m = min(rng.choice([1, 2, 2, 3] if filt != 'hardyes' else ([2] if maxst < 6 else [2, 3])), maxst)
    while True:
        Bs = [rand_dfa(rng.choice([1, 2, 3]), gam, rng, rng.choice([0.3, 0.5, 0.7])) for _ in range(m)]
        if sum(B['S'] for B in Bs) > maxst: continue
        u0, wit = universal(Bs, gam)
        if filt == 'any': break
        if filt == 'hardyes' and u0 and not any(universal([B], gam)[0] for B in Bs): break
        if filt == 'hardno' and not u0 and len(wit) >= minw: break
    if mode == 'pad': Bp = [pad(B, gam) for B in Bs]; sig = gam + ['e']
    else: Bp = Bs; sig = gam
    assert universal(Bp, sig)[0] == u0
    F, k, names = construct(Bp, sig)
    t = time.time()
    a, sol, it = min_le_raw(F, k)
    b, _, it2 = min_le_raw(F, k - 1)
    key = (u0, a, b); stats[key] = stats.get(key, 0) + 1
    flag = '' if (a == u0 and not b) else '  <<<< DISAGREE'
    print(r, 'm', m, 'sizes', [B['S'] for B in Bs], 'n', F[0], 'k', k, 'univ', u0, 'wit', wit, 'min<=k', a, 'min<=k-1', b, 'its', it, it2, '%.1fs' % (time.time() - t), flag, flush=True)
print('SUMMARY (universal, min<=k, min<=k-1):', stats)
