"""Theorem 1 applied to partial instrumentation (idP@q): contract silent doors; check the
prediction on the quotient multigraph against the certified minima.  python3 -I quotient_check.py ROWS.jsonl"""
import json, random, sys, collections
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), ".")]
import regions


def quotient(g, q, seed):
    rng = random.Random(seed)
    nd = len(g["doors"])
    inst = set(rng.sample(range(nd), max(0, round(q * nd))))
    par = {r["id"]: r["id"] for r in g["rooms"]}

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for k, e in enumerate(g["doors"]):
        if k not in inst:
            par[f(e["a"])] = f(e["b"])
    K = sorted({f(r["id"]) for r in g["rooms"]})
    E = [(f(g["doors"][k]["a"]), f(g["doors"][k]["b"])) for k in sorted(inst)]
    return K, E


def predict(K, E):
    adj = {k: set() for k in K}
    loops = set()
    for a, b in E:
        if a == b:
            loops.add(a)
        else:
            adj[a].add(b); adj[b].add(a)
    tri = any(adj[a] & adj[b] for a in K for b in adj[a])
    seen, comps = set(), []
    for k in K:
        if k in seen:
            continue
        st, c = [k], {k}
        seen.add(k)
        while st:
            x = st.pop()
            for y in adj[x] - seen:
                seen.add(y); c.add(y); st.append(y)
        comps.append(c)
    # a component with a loop door is fully localisable (crossing the loop localises)
    tot = 0
    for c in comps:
        if len(c) >= 3 or (c & loops):
            tot += len(c)
        elif len(c) == 2:
            tot += 1
    return tri, bool(loops), max(1, tot)


cache = {}
stat = collections.Counter()
bad = []
for l in open(sys.argv[1]):
    r = json.loads(l)
    s = r["spec"]
    if not s["sens"].startswith("idP@") or s.get("task") != "room" or "error" in r or r.get("u_lb") != r.get("u_ub"):
        continue
    if s["map"] not in cache:
        cache[s["map"]] = regions.load_ipa(s["map"])[0] if s["src"] == "ipa" else json.load(open(s["map"]))
    K, E = quotient(cache[s["map"]], float(s["sens"][4:]), s.get("seed", 0))
    tri, loops, p = predict(K, E)
    U = r["u_lb"]
    key = ("tri" if tri else "trifree", "loops" if loops else "noloops", "eq" if U == p else ("gt" if U > p else "lt"))
    stat[key] += 1
    if not tri and U != p:
        bad.append((s["map"][-12:], s["sens"], s.get("seed"), len(K), U, p))
print(sorted(stat.items()))
print(bad[:20])
