import random, sys
sys.path.insert(0, '..')
from core import min_det
import famsat2
random.seed(int(sys.argv[1])); bad = 0; hist = {}
for it in range(int(sys.argv[2])):
    n = random.randint(2, 4); m = random.randint(1, 3); full = (1 << n) - 1
    trans = [[random.randint(0, full) if random.random() < 0.7 else 1 << random.randrange(n) for v in range(n)] for y in range(m)]
    init = random.randint(1, full)
    ncol = random.randint(2, n)
    col = [random.randint(1, (1 << ncol) - 1) if random.random() < 0.3 else 1 << random.randrange(ncol) for v in range(n)]
    a = min_det(trans, init, col)
    k = 1
    while not famsat2.run(trans, init, col, k)[3]: k += 1
    hist[a] = hist.get(a, 0) + 1
    if a != k: bad += 1; print("MISMATCH", trans, init, col, a, k)
print("crossval famsat2 vs core.min_det, mismatches:", bad, "histogram of min:", sorted(hist.items()))
