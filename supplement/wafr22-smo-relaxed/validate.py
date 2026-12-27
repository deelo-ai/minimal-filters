"""Validate CEGAR-SAT min_le against brute-force enumeration of families on tiny random filters."""
import random, itertools, sys
from r1core import Filt, min_le, survives
seed, reps = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
bad = 0; dist = {}
for r in range(reps):
    n = rng.choice([2, 3, 4]); L = ['a', 'b']
    delta = {}
    for q in range(n):
        for a in L:
            if rng.random() < 0.75: delta[(q, a)] = rng.randrange(n)
    col = [frozenset(c for c in range(3) if rng.random() < 0.5) or frozenset([rng.randrange(3)]) for q in range(n)]
    F = Filt(n, 0, delta, col, L)
    # reachable states only matter; brute force
    cons = [frozenset(S) for t in range(1, n+1) for S in itertools.combinations(range(n), t)
            if set.intersection(*[set(col[q]) for q in S])]
    bf = None
    for k in range(1, n+1):
        if any(survives(F, list(fam)) is None for fam in itertools.combinations(cons, k)):
            bf = k; break
    sat = None
    for k in range(1, n+1):
        if min_le(F, k)[0]: sat = k; break
    dist[(bf, sat)] = dist.get((bf, sat), 0) + 1
    if bf != sat: bad += 1; print('MISMATCH', n, delta, col, bf, sat)
print('bad', bad, 'dist (bruteforce_min, sat_min):', dist)
