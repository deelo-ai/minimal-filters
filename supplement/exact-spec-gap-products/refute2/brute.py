# brute-force min sep for a plain sample (DFAs with <= nmax states) to validate msep
import itertools, random, sys
from msep import *
def brute(A, sigma, nmax=4):
    for n in range(1, nmax+1):
        for delta in itertools.product(range(n), repeat=n*sigma):
            # state reached per word
            reach = {}
            okk = True; need = {}
            for w, b in A.items():
                q = 0
                for a in w: q = delta[q*sigma+a]
                if q in need and need[q] != b: okk = False; break
                need[q] = b
            if okk: return n
    return None
rng = random.Random(int(sys.argv[1])); bad = 0
for it in range(int(sys.argv[2])):
    A = {}
    for _ in range(rng.randint(2, 7)):
        w = tuple(rng.randrange(2) for _ in range(rng.randint(0, 3)))
        if w not in A: A[w] = rng.random() < .5
    b = brute(A, 2)
    s, _ = minsep(plain(A), [0, 1], [0])
    if b is not None and b != s: bad += 1; print('BAD', A, b, s)
print('validated', sys.argv[2], 'bad', bad)
