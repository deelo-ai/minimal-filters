"""Self-test of certcheck.BSGS: order and membership vs brute-force closure on random groups."""
import random, sys
from certcheck import BSGS, mul
rng = random.Random(int(sys.argv[1])); bad = 0; tests = 0
for it in range(int(sys.argv[2])):
    m = rng.randint(1, int(sys.argv[3]) if len(sys.argv)>3 else 7); gens = []
    for _ in range(rng.randint(1, 3)):
        p = list(range(m)); 
        if rng.random() < .5: rng.shuffle(p)
        else:
            i, j = rng.randrange(m), rng.randrange(m); p[i], p[j] = p[j], p[i]
        gens.append(tuple(p))
    e = tuple(range(m)); G = {e}; st = [e]
    while st:
        g = st.pop()
        for s in gens:
            h = mul(g, s)
            if h not in G: G.add(h); st.append(h)
    B = BSGS(m, gens); tests += 1
    if B.order() != len(G): bad += 1; print('ORDER', m, gens, B.order(), len(G))
    for _ in range(20):
        p = list(range(m)); rng.shuffle(p); p = tuple(p)
        if B.contains(p) != (p in G): bad += 1; print('MEMB', gens, p)
print('bsgs tests', tests, 'bad', bad)
