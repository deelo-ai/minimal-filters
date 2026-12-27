import itertools
from scheme import verify
from nopair_exact import world, connected, indep
def walkset(adj, x, r):
    S = {x}
    for _ in range(r): S = {w for v in S for w in adj[v]}
    return S
cnt = 0
for ns in range(2, 6):
    pairs = list(itertools.combinations(range(ns), 2))
    for m in range(len(pairs) + 1):
        for E in itertools.combinations(pairs, m):
            if not connected(ns, E): continue
            for r in range(1, ns):
                for P in itertools.combinations(range(ns), r):
                    if not indep(set(P), E): continue
                    n, succ = world(ns, E, P)
                    adj = succ['c']
                    good = {p: all(verify(n, succ, p, q, mp) for q in adj[p] for mp in succ['o'][p]) for p in P}
                    if all(good.values()): continue
                    # min odd r such that walk of length r from p hits P
                    dodd = {}
                    for p in P:
                        dodd[p] = next((rr for rr in range(1, 4*ns+3, 2) if walkset(adj, p, rr) & set(P)), None)
                    if cnt < 12: print(E, P, good, dodd)
                    cnt += 1
print(cnt)
