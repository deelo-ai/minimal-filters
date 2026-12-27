"""Checks of the product calculus (Theorem 2) on random small families and on the C5 family.
usage: python3 test_product.py SEED COUNT"""
import sys, random, math
from hit import *

def rand_family(rng, m, size):
    fam = set()
    while len(fam) < size:
        fam.add(''.join(rng.choice('01**') for _ in range(m)))
    return sorted(fam)

def c5_family():
    # vertex i, edges {i,i+1}; coordinate e: smaller endpoint gets 0, larger 1
    edges = [(i, (i + 1) % 5) for i in range(5)]
    fam = []
    for v in range(5):
        s = ''
        for (a, b) in edges:
            lo, hi = min(a, b), max(a, b)
            s += '0' if v == lo else ('1' if v == hi else '*')
        fam.append(s)
    return fam

if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    bad = 0; strict = 0
    for it in range(count):
        mF, mG = rng.randint(2, 3), rng.randint(2, 3)
        F = rand_family(rng, mF, rng.randint(2, min(7, 3 ** mF)))
        G = rand_family(rng, mG, rng.randint(2, min(7, 3 ** mG)))
        P = product(F, G)
        hF, hG, hP = h_exact(F), h_exact(G), h_exact(P)
        tF, tG, tP = tau_star(F), tau_star(G), tau_star(P)
        D = max_degree(P)
        ok = (abs(tP - tF * tG) < 1e-6 and tF * hG <= hP + 1e-9 and hF * tG <= hP + 1e-9
              and hP <= hF * hG and hP <= (1 + math.log(D)) * tP + 1e-9)
        if hP < hF * hG: strict += 1
        if not ok:
            bad += 1; print('FAIL', F, G, hF, hG, hP, tF, tG, tP)
    print('random pairs: %d checked, %d failures, %d with h(FxG) < h(F)h(G)' % (count, bad, strict))
    C = c5_family()
    print('C5 family', C, 'h =', h_exact(C), 'tau* = %.4f' % tau_star(C))
    CC = product(C, C)
    print('C5 x C5: h =', h_exact(CC), ' tau* = %.4f' % tau_star(CC), ' h(C5)^2 =', h_exact(C) ** 2)
