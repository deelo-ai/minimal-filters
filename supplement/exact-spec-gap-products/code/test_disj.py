"""sep of the disjunctive product D_k(A) vs sep(A)^k on random layered samples.
usage: test_disj.py SEED N L k others"""
import sys, random, time
from collections import Counter
from sep import *
seed, N, L, k, others = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(seed)
rows = []; t0 = time.time()
for t in range(N):
    A = random_sample(rng, alph=2, maxlen=L, npos=rng.randint(1, 4), nneg=rng.randint(1, 4), fixed_len=True)
    s = min_sep(A)
    P = disj_product(A, k, others=others)
    sk = min_sep(P)
    rows.append((s, sk)); print("row", t, s, sk, len(P), "%.1f" % (time.time()-t0), flush=True)
    if sk < s ** k: print('SUB', s, sk, A, flush=True)
    if sk > k * s ** k + 2: print('ABOVE-UB', s, sk, A, flush=True)
print('disj k', k, 'L', L, others, 'seed', seed, 'N', N, 'time %.1f' % (time.time() - t0))
print('(sep(A), sep(D_k A)) counts:', sorted(Counter(rows).items()))
