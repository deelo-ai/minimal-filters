import sys, random, collections
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '.'))
from sep import *
seed, cnt, n, sig, dens, cyc = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
rng = random.Random(seed); stats = collections.Counter(); done = 0; tries = 0
while done < cnt and tries < 100*cnt:
    tries += 1
    A = rand_nfa(rng, n, sig, dens, cyc)
    if not A.disjoint(): continue
    C = A.cells(); B = A.bad()
    if not C or not any(S & (A.F1|A.F0) for S in C): continue
    # cell independence check
    for S in C:
        assert not any((u, v) in B for u in S for v in S), "cell not independent"
    kap = chromatic(C, B)
    h = subcube_h(C, B, n) if n <= 12 else kap
    ms = minsep(A)
    if ms <= 3 and sig <= 2:
        assert brute_sep(A, ms) and (ms == 1 or not brute_sep(A, ms - 1)), "SAT/brute mismatch"
    assert kap == h, ("helly", kap, h)
    if kap > ms: print("COUNTEREXAMPLE kappa>min", seed, A.tr, A.F1, A.F0); sys.exit(1)
    stats[(kap, ms)] += 1; done += 1
print("seed", seed, "n", n, "cyc", cyc, dict(stats), "done", done)
