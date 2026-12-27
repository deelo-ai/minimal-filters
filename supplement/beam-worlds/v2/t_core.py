import random, sys
from core2 import *
def rnd(seed):
    R = random.Random(seed); n = R.randint(2, 5); Z = ['a', 'b'][:R.randint(1, 2)]
    E = [(u, z, v) for u in range(n) for z in Z for v in range(n) if R.random() < 0.3]
    col = {v: R.sample(['r', 'g', 'b'], R.randint(1, 2)) for v in range(n)}
    return F2(R.sample(range(n), R.randint(1, 2)), E, col, Z)
bad = 0; N = int(sys.argv[2]); s0 = int(sys.argv[1])
for i in range(N):
    F = rnd(s0 * 1000 + i); a = min_sim(F, 8); b = brute_min(F, 3)
    if b is not None and a != b: bad += 1; print('MISMATCH', i, a, b)
    if b is None and a <= 3: bad += 1; print('MISMATCH', i, a, b)
print('checked', N, 'mismatches', bad)
