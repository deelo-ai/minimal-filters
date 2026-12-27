"""Cross-check Theorem A's enumeration decider against the SAT decider and the backtracking
decider of ../pfdm.py on random nondeterministic filters.
usage: python3 test_enum.py SEED TRIALS"""
import sys, random, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import pfdm
from enum_alg import sim_exists_enum

seed, trials = int(sys.argv[1]), int(sys.argv[2])
mode = int(sys.argv[3]) if len(sys.argv) > 3 else 0
rng = random.Random(seed)
bad = 0
hist = {}
for t in range(trials):
    nv = rng.randint(1, 6)
    ny = rng.randint(1, 3)
    V = list(range(nv))
    Y = ['y%d' % i for i in range(ny)]
    Cs = ['a', 'b', 'c'][:rng.randint(2, 3)]
    p = rng.choice([0.15, 0.3, 0.5])
    tr = {}
    for v in V:
        for y in Y:
            S = {u for u in V if rng.random() < p}
            if S:
                tr[(v, y)] = S
    col = {v: set(rng.sample(Cs, rng.choice([1, 1, 1, 2] if mode == 0 else [1]))) for v in V}
    V0 = set(rng.sample(V, rng.randint(1, min(2, nv))))
    F = pfdm.mk(V, V0, Y, tr, col)
    for k in (1, 2, 3):
        if k ** (k * ny) > 300000:
            continue
        a = sim_exists_enum(F, k)
        b = pfdm.sim_exists_sat(F, k)
        c = pfdm.sim_exists_backtrack(F, k) if nv <= 5 else b
        if not (a == b == c):
            bad += 1
            print('MISMATCH', t, k, a, b, c, F)
        hist[(k, a)] = hist.get((k, a), 0) + 1
print('enum vs SAT vs backtrack: trials', trials, 'bad', bad, 'answers', sorted(hist.items()))
