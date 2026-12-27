import sys
sys.path.insert(0, '../code')
import sep as theirs
from msep import freepow
import random
rng = random.Random(5); bad = 0
for it in range(30):
    A = {}
    for _ in range(rng.randint(2, 5)):
        A[tuple(rng.randrange(2) for _ in range(rng.randint(1, 2)))] = rng.random() < .5
    T = theirs.disj_product_free(A, 2, sigma=2)
    mine = {}
    for w, ts in freepow(A, 2, 2).items():
        for i, b in ts.items(): mine[w + (4+i,)] = b
    if T != mine: bad += 1
print('definition match on 30 samples, mismatches', bad)
