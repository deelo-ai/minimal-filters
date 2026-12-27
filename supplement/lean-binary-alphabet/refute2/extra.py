# (a) SSO preservation on random SSO single-coloured G; (b) gamma0 = gamma1 shows the hypothesis is needed
import random
from check import randG, minstates, binG, sim_exists, reachsets, Filt
rng = random.Random(5); sso_tested = 0; sso_bad = 0
for t in range(3000):
    F, C = randG(rng, rng.randint(1, 5), rng.randint(1, 3), 2, rng.choice([0.2, 0.4]), False)
    if any(len(F.out(R)) > 1 for R in reachsets(F)[0]): continue
    n = len(F.Y); e = {y: y for y in F.Y}
    B = binG(F, e, n, 0, 1); sso_tested += 1
    if any(len(B.out(R)) > 1 for R in reachsets(B)[0]): sso_bad += 1
print('SSO instances', sso_tested, 'Bin not SSO:', sso_bad)
# gamma0 = gamma1: G1 = single vertex self-loop colour 0; with g0=g1=0, Bin has a 1-state simulator?
G1 = Filt([0], [0], [0], {(0, 0): {0}}, {0: frozenset([0])})
for g in [(0, 1), (0, 0)]:
    B = binG(G1, {0: 0}, 1, *g)
    print('gammas', g, 'min(Bin G1) =', minstates(B), '(thm predicts 3 when distinct)')
