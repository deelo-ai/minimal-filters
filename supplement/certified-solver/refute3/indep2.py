import random, sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "."))
import indep
def gen2(rng):
    n = rng.randint(5, 16); A = rng.choice([2, 2, 3]); NC = rng.choice([2, 3])
    succ = [[0]*n for _ in range(A)]
    for a in range(A):
        for v in range(n):
            if rng.random() < rng.choice([0.8, 0.95]):
                m = 1 << rng.randrange(n)
                if rng.random() < 0.25: m |= 1 << rng.randrange(n)
                succ[a][v] = m
    col = [(1 << rng.randrange(NC)) if rng.random() < 0.85 else (1 << NC) - 1 - (1 << rng.randrange(NC)) for _ in range(n)]
    col = [c if c else 1 for c in col]
    init = 1 | ((1 << rng.randrange(n)) if rng.random() < 0.3 else 0)
    return n, A, NC, succ, col, init
indep.gen = gen2
indep.main(int(sys.argv[1]), int(sys.argv[2]))
