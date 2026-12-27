"""Full classification check: min(F) predicted for EVERY generalised corridor-with-offices world
(including the degenerate case where no office segment has a c-door), compared with the exact
minimum from our own SAT search (minF).  Exhaustive over ns<=NS segments, all simple graphs,
all office sets (single-door), plus random multi-door / self-loop worlds."""
import sys, itertools, json, random
from collections import Counter
from thmA_check import build, rand_world
from nopair_exact import minF
def predicted(ns, succ):
    P = [v for v in range(ns) if succ['o'][v]]; adj = succ['c']
    hasc = any(adj[v] for v in range(ns))
    if any(adj[p] for p in P):
        return 2 if any(b in P for a in P for b in adj[a]) else 3
    return 2 if (P and hasc) else 1
NS = int(sys.argv[1]); res = Counter(); bad = []
for ns in range(1, NS + 1):
    pairs = list(itertools.combinations(range(ns), 2))
    for m in range(len(pairs) + 1):
        for E in itertools.combinations(pairs, m):
            for r in range(0, ns + 1):
                for P in itertools.combinations(range(ns), r):
                    n, succ = build(ns, E, [[p] for p in P])
                    k, _ = minF(n, succ); pk = predicted(ns, succ)
                    res[(pk, k == pk)] += 1
                    if k != pk: bad.append((ns, E, P, k, pk))
rng = random.Random(7)
for _ in range(int(sys.argv[2])):
    ns, E, offices = rand_world(rng, 9, True)
    if rng.random() < 0.2: offices = []
    n, succ = build(ns, E, offices)
    k, nb = minF(n, succ); pk = predicted(ns, succ)
    res[('rand', pk, k == pk)] += 1
    if k != pk: bad.append((ns, E, offices, k, pk))
print(json.dumps({str(a): b for a, b in sorted(res.items(), key=str)})); print('bad', len(bad), bad[:3])
