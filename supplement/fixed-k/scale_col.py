"""Larger instances: compressed colouring filter F_G (|V| = l+3) vs direct SAT 3-colouring."""
import random, sys, time
from pysat.solvers import Cadical153
from pfdm import det, sim_exists_sat
from constructions import col_filter, sperner_codes

def col3(n, E):
    v = lambda u, c: 3 * u + c + 1
    cl = [[v(u, 0), v(u, 1), v(u, 2)] for u in range(n)]
    cl += [[-v(a, c), -v(b, c)] for a, b in E for c in range(3)]
    with Cadical153(bootstrap_with=cl) as s:
        return s.solve()

rng = random.Random(int(sys.argv[1]))
n = int(sys.argv[2]); trials = int(sys.argv[3])
for t in range(trials):
    m = int(n * rng.uniform(2.0, 2.6))
    E = set()
    while len(E) < m:
        a, b = rng.sample(range(n), 2)
        E.add((a, b))
    E = list(E)
    t0 = time.time()
    F = col_filter(n, E)
    D = det(F)
    r3 = sim_exists_sat(F, 3, D)
    r2 = sim_exists_sat(F, 2, D)
    c3 = col3(n, E)
    assert r3 == c3 and not r2
    print('N=%d |E|=%d  |V(F)|=%d  |Y|=%d  D=|Reach|=%d  min<=3: %s  3-col: %s  (%.1fs)' %
          (n, m, len(F['V']), len(F['Y']), len(D[0]), r3, c3, time.time() - t0))
