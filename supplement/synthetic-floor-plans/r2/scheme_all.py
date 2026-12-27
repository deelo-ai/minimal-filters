import sys, itertools
from collections import Counter
from scheme import verify
from nopair_exact import world, connected, indep
res = Counter(); bad = []
for ns in range(2, int(sys.argv[1]) + 1):
    pairs = list(itertools.combinations(range(ns), 2))
    for m in range(len(pairs) + 1):
        for E in itertools.combinations(pairs, m):
            if not connected(ns, E): continue
            for r in range(1, ns):
                for P in itertools.combinations(range(ns), r):
                    if not indep(set(P), E): continue
                    n, succ = world(ns, E, P)
                    allok = all(verify(n, succ, p, q, mp) for p in P for q in succ['c'][p] for mp in succ['o'][p])
                    res[allok] += 1
                    if not allok and len(bad) < 5: bad.append((ns, E, P))
print(dict(res), bad)
