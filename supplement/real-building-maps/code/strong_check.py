"""Theorem 2 check: id beams, exact localisation-status reporter
   L = N3 + chi'_s(G3) + [V0 state] (+ 2-room components), connected n>=3: L = n + 1 + chi'_s(G).
chi'_s = chromatic number of the square of the line graph of the simple room graph (strong chromatic
index), computed exactly with SAT.  python3 -I strong_check.py ROWS.jsonl..."""
import json, sys, collections, itertools
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), ".")]
import regions, graphinv
from pysat.solvers import Cadical153 as Solver


def max_clique(nv, E):
    N = [set() for _ in range(nv)]
    for a, b in E:
        N[a].add(b); N[b].add(a)
    best = []

    def bk(R, P, X):
        nonlocal best
        if not P and not X:
            if len(R) > len(best):
                best = R
            return
        if len(R) + len(P) <= len(best):
            return
        u = max(P | X, key=lambda x: len(N[x] & P))
        for v in list(P - N[u]):
            bk(R + [v], P & N[v], X & N[v])
            P = P - {v}; X = X | {v}
    bk([], set(range(nv)), set())
    return best


def chi(nv, E):
    """exact chromatic number: SAT from k = omega upward, clique members pinned to colours."""
    if nv == 0:
        return 0
    cl = max_clique(nv, E)
    for k in range(max(1, len(cl)), nv + 1):
        var = lambda i, c: i * k + c + 1
        s = Solver()
        for i in range(nv):
            s.add_clause([var(i, c) for c in range(k)])
        for a, b in E:
            for c in range(k):
                s.add_clause([-var(a, c), -var(b, c)])
        for t, i in enumerate(cl):
            s.add_clause([var(i, t)])
        if s.solve():
            return k


def predict(g):
    R = [r["id"] for r in g["rooms"]]
    adj = {r: set() for r in R}
    for e in g["doors"]:
        adj[e["a"]].add(e["b"]); adj[e["b"]].add(e["a"])
    inv = graphinv.invariants(g)
    pairs = sorted({(min(a, b), max(a, b)) for a in R for b in adj[a]})
    # only pairs in components of size >= 3 can be left; pairs of 2-room comps are permanent beliefs
    comp = {}
    for r in R:
        if r in comp:
            continue
        st, c = [r], {r}
        comp[r] = r
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in comp:
                    comp[y] = r; st.append(y)
    size = collections.Counter(comp.values())
    P3 = [p for p in pairs if size[comp[p[0]]] >= 3]
    n2 = sum(1 for k, v in size.items() if v == 2)
    idx = {p: i for i, p in enumerate(P3)}
    E = []
    for (a, b), (c, d) in itertools.combinations(P3, 2):
        if {a, b} & {c, d} or any(y in adj[x] for x in (a, b) for y in (c, d)):
            E.append((idx[(a, b)], idx[(c, d)]))
    cs = chi(len(P3), E)
    # V0 needs its own state iff some component has >= 3 rooms (then V0 conflicts with every pair);
    # 2-room components: their pair belief is permanent ('?') and compatible with V0 and with each
    # other only if not adjacent (they are in different components, so always compatible)
    v0 = 1 if inv["nbig"] > 0 else 0
    q2 = 1 if n2 > 0 else 0          # all permanent pairs (and V0 if no big comp) share one '?' state
    if inv["nbig"] == 0:
        return max(1, q2 + 0) if n2 else 1, cs
    return inv["nbig"] + cs + v0 + 0, cs   # permanent pairs can share V0's state? (checked empirically)


if __name__ == "__main__":
    st = collections.Counter(); bad = []
    cache = {}
    for f in sys.argv[1:]:
        for l in open(f):
            r = json.loads(l)
            s = r["spec"]
            if s["sens"] != "id" or s.get("task") != "room" or "error" in r or r.get("l_lb") != r.get("l_ub"):
                continue
            if s["map"] not in cache:
                cache[s["map"]] = regions.load_ipa(s["map"])[0] if s["src"] == "ipa" else json.load(open(s["map"]))
            g = cache[s["map"]]
            p, cs = predict(g)
            ok = p == r["l_lb"]
            st[ok] += 1
            if not ok:
                bad.append((s["map"][-14:], graphinv.invariants(g)["n2"], r["l_lb"], p, cs, r["reach"]))
    print(st); print(bad[:15])
