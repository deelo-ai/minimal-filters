import sys, random, itertools
from core import *
def chi(n, E):
    for k in range(1, n + 1):
        for c in itertools.product(range(k), repeat=n):
            if all(c[i] != c[j] for i, j in E): return k
def WG(n, E, model):
    beams = []; col = {('r',): frozenset(['+'])}
    for i in range(n):
        col[('u', i)] = frozenset(['-']); beams.append((('r',), 'x%d' % i, ('u', i)))
    for (i, j) in E:
        e = 'y%d_%d' % (i, j)
        col[('l', i, j, i)] = frozenset(['+']); col[('l', i, j, j)] = frozenset(['-'])
        beams.append((('u', i), e, ('l', i, j, i))); beams.append((('u', j), e, ('l', i, j, j)))
    delta = {}
    labs = sorted(set(b[1] for b in beams))
    if model == 'dir':
        Y = [(l, 1) for l in labs] + [(l, -1) for l in labs]
        for a, l, b in beams:
            delta.setdefault((a, (l, 1)), set()).add(b); delta.setdefault((b, (l, -1)), set()).add(a)
    else:
        Y = labs
        for a, l, b in beams:
            delta.setdefault((a, l), set()).add(b); delta.setdefault((b, l), set()).add(a)
    return dict(V=list(col), V0={('r',)}, Y=Y, delta=delta, col=col, C=frozenset(['+', '-']))
rng = random.Random(int(sys.argv[1])); bad = 0
for it in range(int(sys.argv[2])):
    n = rng.randint(2, 6); E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < rng.choice([.3, .5, .8])]
    c = chi(n, E)
    for model in ('dir', 'und'):
        m = min_sim(WG(n, E, model), kmax=8)
        ok = (m == c + 1); bad += not ok
        print(n, len(E), model, 'chi', c, 'min', m, 'OK' if ok else 'MISMATCH', flush=True)
print('bad', bad)
