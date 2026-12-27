# Hypothesis H(R1): for deterministic F, every consistent family whose saturated NFA survives on L(F)
# also admits a deterministic selection (det_ok).  Random families, not only minimal ones.
import random, sys
from ndgap import rand_filter, consistent, survives, det_ok
seed, n, m, ncol, pdef, reps, fams = map(float, sys.argv[1:8]); seed=int(seed); n=int(n); m=int(m); ncol=int(ncol); reps=int(reps); fams=int(fams)
rng = random.Random(seed); cnt = 0; bad = 0
for r in range(reps):
    delta, col = rand_filter(n, m, ncol, pdef, rng); nn = len(delta)
    cand = [U for U in range(1, 1 << nn) if consistent(U, col, nn)]
    for t in range(fams):
        k = rng.randint(1, min(len(cand), nn + 1))
        fam = tuple(rng.sample(cand, k))
        if survives(fam, delta, nn, m, False):
            cnt += 1
            if not det_ok(fam, delta, nn, m, False):
                bad += 1
                if bad <= 5: print('COUNTER', delta, col, fam, flush=True)
print('surviving families', cnt, 'without det selection', bad)
