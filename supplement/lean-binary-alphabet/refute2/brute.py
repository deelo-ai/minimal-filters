# Validate SAT oracle against exhaustive enumeration of deterministic filters (N<=3, |Y|<=2)
import random, sys, itertools
from check import Filt, reachsets, sim_exists, randG
def simulates(F, N, delta, colour):
    # BFS product of (H state, G reach set)
    start = (0, F.V0); seen = {start}; st = [start]
    while st:
        q, R = st.pop()
        if colour[q] not in F.out(R): return False
        for yi, y in enumerate(F.Y):
            R2 = F.post(R, y)
            if not R2: continue
            p = delta[q * len(F.Y) + yi]
            if p is None: return False
            if (p, R2) not in seen: seen.add((p, R2)); st.append((p, R2))
    return True
def brute_exists(F, N, cols):
    for delta in itertools.product([None] + list(range(N)), repeat=N * len(F.Y)):
        for colour in itertools.product(cols, repeat=N):
            if simulates(F, N, delta, colour): return True
    return False
rng = random.Random(int(sys.argv[1])); bad = 0; cnt = 0
for t in range(int(sys.argv[2])):
    F, C = randG(rng, rng.randint(1, 4), rng.randint(1, 2), rng.randint(2, 3), rng.choice([0.3, 0.5]), rng.random() < 0.5)
    for N in (1, 2, 3):
        if N == 3 and len(F.Y) == 2 and rng.random() < 0.7: continue
        a = sim_exists(F, N); b = brute_exists(F, N, C); cnt += 1
        if a != b: bad += 1; print('DISAGREE', N, a, b, F.V0, F.tau, F.c)
print('checks', cnt, 'disagreements', bad)
