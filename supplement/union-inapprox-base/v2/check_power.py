"""Exhaustive check of Lemma 5.1 (cheap power + trailing padding): the NFAs M_k' present exactly
A'(u, j x y) = A(u_j, x) for j<k and [r] for j>=k, on random NFAs (cycles, several initial/final
states, '#' transitions anywhere; totality not needed for this statement)."""
import sys, random
from boxlib import *
seed = int(sys.argv[1]); trials = int(sys.argv[2])
rng = random.Random(seed); stats = dict(cases=0, strings=0)
for tr in range(trials):
    ell = rng.randint(1, 2); L = rng.randint(1, 2); r = rng.randint(1, 3)
    box = Box(ell, L, [random_nfa(rng.randint(1, 4), rng) for _ in range(r)])
    for k in (1, 2, 3, 4):
        for t in (0, 1, 2):
            if k * ell > 6: continue
            P = cheap_power(box, k, t)
            T = P.table(); I = intended_power_table(box, k, t)
            assert T.keys() == I.keys()
            for key in T:
                if T[key] != I[key]:
                    print('MISMATCH', tr, ell, L, k, t, key, T[key], I[key]); sys.exit(1)
            stats['cases'] += 1; stats['strings'] += len(T) * r
print('ALL OK', stats)
