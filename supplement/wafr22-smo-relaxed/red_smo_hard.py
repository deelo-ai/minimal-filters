"""Targeted instances: m>=2; YES instances where no single DFA is universal; NO instances whose
shortest witness has length >= 2.  Padded reduction; checks min<=k iff universal, min>=k."""
import random, sys
from red_smo import rand_cdfa, union_universal, pad, build, intended_family
from r1core import min_le, survives
seed, reps, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; rng = random.Random(seed); gam = ['a', 'b']
stats = {}
for r in range(reps):
    want_yes = (mode == 'yes')
    while True:
        m = 2; Bs = [rand_cdfa(rng.choice([1, 2]), gam, rng, 0.5) for _ in range(m)]
        if sum(B[0] for B in Bs) > 4: continue
        uni, wit = union_universal(Bs, gam)
        if want_yes and uni and not any(union_universal([B], gam)[0] for B in Bs): break
        if not want_yes and not uni and len(wit) >= 2: break
    Bp = [pad(B, gam) for B in Bs]; sig = gam + ['e']
    F, k, names = build(Bp, sig)
    ok_int = survives(F, intended_family(Bp, F, names)) is None
    a, _, _ = min_le(F, k); b, _, _ = min_le(F, k - 1)
    key = (uni, ok_int, a, b); stats[key] = stats.get(key, 0) + 1
    print(r, Bs, 'universal', uni, 'witness', wit, 'intended', ok_int, 'min<=k', a, 'min<=k-1', b, flush=True)
print('SUMMARY (universal, intended_ok, min<=k, min<=k-1):', stats)
