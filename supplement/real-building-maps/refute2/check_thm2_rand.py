import random, sys
from mymin import minimum
from check_small import strong_index
def comps(nodes, edges):
    par = {v: v for v in nodes}
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for a, b in edges: par[f(a)] = f(b)
    return f
random.seed(int(sys.argv[1])); bad = 0; tested = 0
for it in range(int(sys.argv[2])):
    n = random.randint(3, 7); m = random.randint(1, 8)
    E = [tuple(random.sample(range(n), 2)) for _ in range(m)]
    f = comps(range(n), E); C = {}
    for v in range(n): C.setdefault(f(v), []).append(v)
    G3 = {v for zs in C.values() if len(zs) >= 3 for v in zs}
    if not G3: continue
    E3 = [e for e in E if e[0] in G3]
    relab = {v: i for i, v in enumerate(sorted(G3))}
    pred = len(G3) + strong_index(len(G3), [(relab[a], relab[b]) for a, b in E3]) + 1
    mm, reach = minimum(n, E, 'L', lo=pred - 1, hi=pred + 3)
    tested += 1
    if mm != pred: bad += 1; print("MISMATCH", n, E, mm, pred, flush=True)
print("tested", tested, "bad", bad)
