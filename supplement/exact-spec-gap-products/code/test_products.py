"""Exact SAT test of multiplicativity of min_sep under several products.
usage: python3 test_products.py SEED N KIND
KIND in shuffle-and shuffle-xor sync-and sync-xor seq-and subst
"""
import random, sys, time, json
from sep import *

seed, N, kind = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = random.Random(seed)
stats = {'lt': 0, 'eq': 0, 'gt': 0}
rows = []
t0 = time.time()
for t in range(N):
    fixed = kind.startswith('sync')
    if kind == 'subst':
        I = random_sample(rng, alph=2, maxlen=rng.choice([2, 3]), npos=rng.randint(1, 3), nneg=rng.randint(1, 3), fixed_len=False)
        J = random_sample(rng, alph=2, maxlen=2, npos=rng.randint(1, 2), nneg=rng.randint(1, 2))
    else:
        L = rng.choice([2, 3])
        I = random_sample(rng, alph=2, maxlen=L, npos=rng.randint(1, 3), nneg=rng.randint(1, 3), fixed_len=fixed)
        J = random_sample(rng, alph=2, maxlen=L if fixed else rng.choice([2, 3]), npos=rng.randint(1, 3), nneg=rng.randint(1, 3), fixed_len=fixed)
    op = kind.split('-')[1] if '-' in kind else None
    if kind.startswith('shuffle'): P = shuffle_product(I, J, op)
    elif kind.startswith('sync'): P = sync_product(I, J, op)
    elif kind.startswith('seq'): P = seq_product(I, J, op)
    else: P = subst_product(I, J)
    s1, s2 = min_sep(I), min_sep(J)
    s12 = min_sep(P)
    prod = s1 * s2
    c = 'lt' if s12 < prod else ('eq' if s12 == prod else 'gt')
    stats[c] += 1
    rows.append((s1, s2, s12))
    if c == 'gt' or (c == 'lt' and s12 < max(s1, s2)):
        print('NOTE', c, s1, s2, s12, 'I=', I, 'J=', J, flush=True)
from collections import Counter
print(kind, 'seed', seed, 'N', N, stats, 'time %.1f' % (time.time() - t0))
print('table (s1,s2,s12):count', sorted(Counter(rows).items()))
