import random, itertools, sys
from rawsolve import min_le_raw, check
def brute(F, k):
    n, q0, d, col, L = F
    colours = sorted(set().union(*col))
    pairs = [(u, a) for u in range(k) for a in L]
    for Imask in range(1, 2**k):
        I = [u for u in range(k) if Imask >> u & 1]
        for cv in itertools.product(colours, repeat=k):
            cvs = [frozenset([c]) for c in cv]
            for bits in itertools.product(range(2**k), repeat=len(pairs)):
                E = {pr: [v for v in range(k) if b >> v & 1] for pr, b in zip(pairs, bits)}
                if check(F, k, I, E, cvs) is None: return True
    return False
seed, reps = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
bad = 0; dist = {}
for r in range(reps):
    n = rng.choice([2, 3, 4, 5]); L = ['a', 'b']
    d = {(q, a): rng.randrange(n) for q in range(n) for a in L if rng.random() < 0.8}
    col = [frozenset(c for c in range(3) if rng.random() < 0.45) or frozenset([rng.randrange(3)]) for q in range(n)]
    F = (n, 0, d, col, L)
    for k in (1, 2):
        a1 = brute(F, k); a2 = min_le_raw(F, k)[0]
        dist[(k, a1, a2)] = dist.get((k, a1, a2), 0) + 1
        if a1 != a2: bad += 1; print('MISMATCH', d, col, k, a1, a2)
print('bad', bad, dist)
