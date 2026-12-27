"""two-way deterministic tree worlds (no aliasing, known start): min = chi(G)+1.
F_G of the paper's Thm np-classes, made two-way (directional: reverse letters ~z;
undirected: same letter both ways).  Checks min via exact SAT against brute-force chi(G)."""
import random, itertools, sys
from filt import Filter, min_states
from world import bar
def chi(n, E):
    for K in range(1, n + 1):
        for col in itertools.product(range(K), repeat=n):
            if all(col[i] != col[j] for i, j in E):
                return K
def FG(n, E, mode):
    V = ['r'] + ['u%d' % i for i in range(n)]; col = {'r': {'+'}}
    T = set()
    for i in range(n):
        col['u%d' % i] = {'-'}; T.add(('r', 'x%d' % i, 'u%d' % i))
    for (i, j) in E:
        a, b = ('l', i, j, i), ('l', i, j, j); V += [a, b]; col[a] = {'+'}; col[b] = {'-'}
        T.add(('u%d' % i, 'y%d_%d' % (i, j), a)); T.add(('u%d' % j, 'y%d_%d' % (i, j), b))
    E2 = set(); Z = set()
    for (p, z, q) in T:
        E2.add((p, z, q)); Z.add(z)
        if mode == 'dir':
            E2.add((q, bar(z), p)); Z.add(bar(z))
        else:
            E2.add((q, z, p))
    return Filter(V, {'r'}, sorted(Z, key=repr), E2, col)
rng = random.Random(int(sys.argv[1])); ok = 0
for tr in range(int(sys.argv[2])):
    n = rng.randint(2, 6); E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.5]
    c = chi(n, E)
    for mode in ('dir', 'undir'):
        m = min_states(FG(n, E, mode), kmax=n + 3)
        assert m == c + 1, (n, E, mode, m, c)
        ok += 1
    print(n, len(E), 'chi=%d  min(two-way F_G)=%d (both modes)' % (c, m), flush=True)
print('ALL OK', ok)
