"""Attack T2: random families F,G; check tau* multiplicativity, h(FxG) bounds, H(Delta) bound.
usage: python3 test_t2.py SEED COUNT MMAX PMAX"""
import sys, random, math
from core import h_of, tau_of, delta, product

def H(n): return sum(1.0 / i for i in range(1, n + 1))

def randfam(rng, m, pmax):
    k = rng.randint(1, pmax)
    return list({''.join(rng.choice('01**') for _ in range(m)) for _ in range(k)})

seed, cnt, mmax, pmax = map(int, sys.argv[1:5])
rng = random.Random(seed)
fails = 0; strict = 0; tight_c = 0
for it in range(cnt):
    m1, m2 = rng.randint(1, mmax), rng.randint(1, mmax)
    F, G = randfam(rng, m1, pmax), randfam(rng, m2, pmax)
    hF, _ = h_of(F, m1); hG, _ = h_of(G, m2)
    tF, tG = tau_of(F, m1), tau_of(G, m2)
    P = product(F, G)
    hP, _ = h_of(P, m1 + m2, ub=hF * hG)
    tP = tau_of(P, m1 + m2)
    ok = True
    if abs(tP - tF * tG) > 1e-6: ok = False; print('TAU-MULT FAIL', F, G, tP, tF, tG)
    if hP > hF * hG: ok = False; print('UPPER FAIL', F, G)
    if hP < max(tF * hG, hF * tG) - 1e-6: ok = False; print('LOWER FAIL', F, G, hP, tF, hG, hF, tG)
    for fam, mm, hh, tt in ((F, m1, hF, tF), (G, m2, hG, tG), (P, m1 + m2, hP, tP)):
        D = delta(fam, mm)
        if hh > H(D) * tt + 1e-6 or hh > (1 + mm * math.log(3)) * tt + 1e-6:
            ok = False; print('GREEDY FAIL', fam, hh, tt, D)
    if not ok: fails += 1
    if hP < hF * hG: strict += 1; print('strict', F, G, hF, hG, hP, tF, tG)
    if abs(hP - max(math.ceil(tF * hG - 1e-9), math.ceil(hF * tG - 1e-9))) < 1e-9: tight_c += 1
print('checked', cnt, 'fails', fails, 'strict h(FxG)<h(F)h(G):', strict, 'lower bound (c) tight:', tight_c)
