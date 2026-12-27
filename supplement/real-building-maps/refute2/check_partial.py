"""Random tests of Theorem 1' (disconnected, multigraph) and Corollary 1 (silent doors, loops)."""
import random, itertools, sys
from mymin import minimum
def comps(nodes, edges):
    par = {v: v for v in nodes}
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for a, b in edges: par[f(a)] = f(b)
    return f
def predict(n, doors, silent):
    f = comps(range(n), silent)
    zones = sorted(set(f(v) for v in range(n)))
    zd = [(f(a), f(b)) for a, b in doors]
    g = comps(zones, zd)
    C = {}
    for z in zones: C.setdefault(g(z), []).append(z)
    loopc = {g(a) for a, b in zd if a == b}
    S = {(a, b) for a, b in zd if a != b} | {(b, a) for a, b in zd if a != b}
    tri = any((a,b) in S and (b,c) in S and (a,c) in S for a,b,c in itertools.combinations(zones,3))
    tot = 0
    for r, zs in C.items():
        if len(zs) >= 3 or r in loopc: tot += len(zs)
        elif len(zs) == 2: tot += 1
    return max(1, tot), tri
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
bad = 0; tested = 0; tri_ct = 0
for it in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    n = random.randint(2, 7)
    m = random.randint(0, 9)
    E = [tuple(random.sample(range(n), 2)) for _ in range(m)]
    sil = [e for e in E if random.random() < 0.35]
    doors = [e for e in E if e not in sil or random.random() < 0.0]
    doors = [e for e in E if e not in sil]
    if not doors: continue
    pred, tri = predict(n, doors, sil)
    lo = max(1, pred - 1)
    mm, reach = minimum(n, doors, 'U', silent=sil, lo=lo, hi=pred + 12)
    tested += 1
    if tri:
        tri_ct += 1
        if mm is not None and mm <= pred: bad += 1; print("TRI not above", n, doors, sil, mm, pred)
    elif mm != pred:
        bad += 1; print("MISMATCH", n, doors, sil, "min", mm, "pred", pred, flush=True)
print("tested", tested, "tri", tri_ct, "bad", bad)
