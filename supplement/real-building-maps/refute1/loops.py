"""Corollary 1 check on zone multigraphs with loop doors and parallel doors (own SAT)."""
import random, itertools, json, sys
from mysat import tracker, feasible
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
def pred(n, doors):
    adj = {v: set() for v in range(n)}; loops = set()
    for a, b in doors:
        if a == b: loops.add(a)
        else: adj[a].add(b); adj[b].add(a)
    seen = set(); tot = 0
    for v in range(n):
        if v in seen: continue
        c = {v}; st = [v]; seen.add(v)
        while st:
            x = st.pop()
            for y in adj[x] - seen: seen.add(y); c.add(y); st.append(y)
        if len(c) >= 3 or (c & loops): tot += len(c)
        elif len(c) == 2: tot += 1
    tri = any(b in adj[a] and c in adj[a] and c in adj[b] for a, b, c in itertools.combinations(range(n), 3))
    return max(1, tot), tri
bad = 0; cnt = 0
for it in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    n = random.randint(1, 6); m = random.randint(0, 8)
    doors = [(random.randrange(n), random.randrange(n)) for _ in range(m)]
    if random.random() < 0.5: doors = [(a, b) for a, b in doors if a != b] + [(a, a) for a, b in doors[:1]]
    p, tri = pred(n, doors)
    if tri: continue
    order, delta = tracker(n, doors)
    a = feasible(n, doors, 'U', p, order, delta); b = feasible(n, doors, 'U', p - 1, order, delta) if p > 1 else False
    cnt += 1
    if not a or b:
        bad += 1; print("MISMATCH", n, doors, p, a, b, flush=True)
print("# checked", cnt, "mismatches", bad)
