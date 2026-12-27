"""Ablation: the trivial-holonomy formula of Corollary T applied to worlds WITH cycles must fail sometimes."""
import sys, random
from world import random_world, check_sim
from test_tree_k1 import poly_refuted
rng = random.Random(int(sys.argv[1])); st = {'agree': 0, 'mismatch': 0}
for it in range(int(sys.argv[2])):
    n = rng.randint(3, 8)
    W = random_world(rng, n, rng.randint(1, 2), rng.randint(0, 1), rng.choice([.8, 1.0]), 2, rng.randint(2, min(4, n)))
    for c in range(2):
        ok, _ = check_sim(W, [[0] * len(W['delta'])], [c])
        st['agree' if poly_refuted(W, c) == (not ok) else 'mismatch'] += 1
print('cyclic worlds, tree formula:', st)
