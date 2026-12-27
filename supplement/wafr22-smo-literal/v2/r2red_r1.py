# Same instances as r2red.py, but deciding min <= k under reading R1 (compatibility only on L(F)).
import random, sys
from r2red import union_universal, build, min_le, rand_dfa
seed, reps = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
stats = {}
for r in range(reps):
    md = rng.choice([1, 2, 2, 3]); sig = 2
    Ds = [rand_dfa(rng.choice([1, 2]), sig, rng.choice([0.5, 0.7, 0.9]), rng) for _ in range(md)]
    uni = union_universal(Ds, sig); delta, col, k = build(Ds, sig)
    ok, _ = min_le(delta, col, k, R2=False)
    stats[(uni, ok)] = stats.get((uni, ok), 0) + 1
print('(universal, R1 min<=k) counts:', stats)
