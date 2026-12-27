"""Vertex-single-output depth-2 tree T_G^so (root {1}, x_u {2}, leaves {1}/{2}): min = chi+1.
usage: python3 test_tgso.py SEED TRIALS"""
import sys, os, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import pfdm
def chi(n, E):
    for q in range(1, n + 1):
        for cs in itertools.product(range(q), repeat=n):
            if all(cs[u] != cs[w] for u, w in E):
                return q
seed, trials = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); bad = 0; h = {}
for t in range(trials):
    n = rng.randint(2, 7); E = [(u, w) for u in range(n) for w in range(u + 1, n) if rng.random() < 0.5]
    if not E: continue
    V = ['r'] + ['x%d' % u for u in range(n)]; tr = {}; col = {'r': {1}}
    for u in range(n): tr[('r', 'a%d' % u)] = {'x%d' % u}; col['x%d' % u] = {2}
    for i, (u, w) in enumerate(E):
        V += ['p%d' % i, 'm%d' % i]; col['p%d' % i] = {1}; col['m%d' % i] = {2}
        tr[('x%d' % u, 'e%d' % i)] = {'p%d' % i}; tr[('x%d' % w, 'e%d' % i)] = {'m%d' % i}
    Y = ['a%d' % u for u in range(n)] + ['e%d' % i for i in range(len(E))]
    F = pfdm.mk(V, {'r'}, Y, tr, col); c = chi(n, E); m = pfdm.min_sat(F)
    h[c] = h.get(c, 0) + 1
    if m != c + 1: bad += 1; print('BAD', n, E, c, m)
print('trials', sum(h.values()), 'chi distribution', sorted(h.items()), 'bad', bad)
