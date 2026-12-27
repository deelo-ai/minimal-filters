"""validate the SAT encoding against brute force over all DFAs with <=3 states"""
import random, sys
from filt import min_states, brute_min
from test_universality import rand_filter
rng = random.Random(int(sys.argv[1])); n_ok = 0
for tr in range(int(sys.argv[2])):
    F = rand_filter(rng, rng.randint(2, 4), ['a', 'b'], [0, 1, 2], rng.choice([0.2, 0.3, 0.45]))
    m = min_states(F, kmax=8); b = brute_min(F, kmax=3)
    assert (m <= 3 and b == m) or (m > 3 and b is None), (m, b)
    n_ok += 1
print('SAT == brute force on', n_ok, 'random filters')
