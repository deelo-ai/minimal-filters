"""Own lower bound: pairs of reachable beliefs that can never share a deterministic estimator
state (some common continuation w leads both to beliefs with disjoint colour sets); max clique
via SAT/greedy.  Plus own SAT upper bound at given k."""
import sys, json, itertools
sys.path.insert(0, '..')
from collections import deque
import analyse
from mysat import beliefs, feasible
spec = json.loads(sys.argv[1]); kup = int(sys.argv[2])
F, w = analyse.build(spec)
L, E, C, Y = beliefs(F); n = len(L)
# compatible pairs = greatest fixpoint: (i,j) bad if C disjoint or some y with both defined leads to bad
bad = set((i, j) for i in range(n) for j in range(n) if not (C[i] & C[j]))
changed = True
while changed:
    changed = False
    for i in range(n):
        for j in range(n):
            if (i, j) in bad: continue
            for y in Y:
                if (i, y) in E and (j, y) in E and (E[(i, y)], E[(j, y)]) in bad:
                    bad.add((i, j)); changed = True; break
# exact max clique via pysat RC2-free approach: incremental cardinality
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
best = 0
for k in range(1, n + 1):
    pool = IDPool(); x = [pool.id(i) for i in range(n)]
    cl = [[-x[i], -x[j]] for i in range(n) for j in range(i + 1, n) if (i, j) not in bad]
    cl += CardEnc.atleast(x, k, vpool=pool, encoding=EncType.seqcounter).clauses
    s = Cadical153(bootstrap_with=cl)
    if s.solve(): best = k; s.delete()
    else: s.delete(); break
print(json.dumps({"spec": spec, "reach": n, "n": len(F.V), "singletons": sum(len(B) == 1 for B in L),
                  "clique_lb": best, f"sat_at_{kup}": feasible(L, E, C, Y, sorted({c for x in C for c in x}, key=str), kup)}))
