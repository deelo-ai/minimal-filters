"""Compare min(F_id) - n with graph invariants on the exhaustive small-graph data."""
import json, itertools, sys
rows = [json.loads(l) for f in sys.argv[1:] for l in open(f) if l.startswith("{")]


def chi(vs, E):
    vs = list(vs)
    if not vs:
        return 0
    for k in range(1, len(vs) + 1):
        for col in itertools.product(range(k), repeat=len(vs)):
            c = dict(zip(vs, col))
            if all(c[a] != c[b] for a, b in E if a in c and b in c):
                return k


def inv(r):
    n, E = r["n"], [tuple(e) for e in r["E"]]
    S = set(E)
    adj = {v: set() for v in range(n)}
    for a, b in E:
        adj[a].add(b); adj[b].add(a)
    tri_edges = {e for e in E if adj[e[0]] & adj[e[1]]}
    s_chi = sum(chi(adj[c], E) - 1 for c in range(n) if adj[c])
    s_chi2 = sum(chi(adj[c], E) for c in range(n) if adj[c])
    return dict(m=len(E), tri=r["tri"], tri_e=len(tri_edges), schi=s_chi, schi2=s_chi2)


bad = {}
for r in rows:
    d = r["min"] - r["n"]
    iv = inv(r)
    for k, v in iv.items():
        bad.setdefault(k, [0, 0, 0])
        bad[k][0 if v == d else (1 if v > d else 2)] += 1
print("invariant: [equal, invariant>min-n, invariant<min-n]")
for k, v in bad.items():
    print(k, v)
# also test: min <= n + tri_e ? and min vs 1+m+n (reach)
print("min<=1+m+n:", all(r["min"] <= 1 + len(r["E"]) + r["n"] for r in rows))
for r in rows:
    if r["n"] <= 4:
        print(r["n"], r["E"], "min-n", r["min"] - r["n"], inv(r))
