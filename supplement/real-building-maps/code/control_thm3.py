"""Check Theorem 3 on the rewired (often disconnected) control graphs, id/room.  python3 -I control_thm3.py"""
import json
import os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../")
def inv(g):
    R = [r["id"] for r in g["rooms"]]; adj = {r: set() for r in R}; loops = set()
    for e in g["doors"]:
        if e["a"] == e["b"]: loops.add(e["a"])
        else: adj[e["a"]].add(e["b"]); adj[e["b"]].add(e["a"])
    seen, comps = set(), []
    for r in R:
        if r in seen: continue
        st, C = [r], {r}; seen.add(r)
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); C.add(y); st.append(y)
        comps.append(C)
    tri = sum(1 for a in R for b in adj[a] if b > a for c in adj[a] & adj[b] if c > b)
    N = sum(len(C) for C in comps if len(C) >= 3 or C & loops) + sum(1 for C in comps if len(C) == 2 and not C & loops)
    return max(1, N), tri, len(comps)
ok = bad = 0
for l in open(D + "csv/control.jsonl"):
    r = json.loads(l)
    if r["spec"]["sens"] != "id": continue
    pred, tri, nc = inv(json.load(open(r["spec"]["map"])))
    lb, ub = r.get("u_lb"), r.get("u_ub")
    if lb is None: continue
    if tri == 0:
        good = lb <= pred and (ub is None or ub >= pred) and lb == ub == pred if lb == ub else lb <= pred <= (ub or 10**9)
    else:
        good = (ub is None or ub >= pred + 1)
    tag = "exact" if lb == ub else "interval"
    print(r["spec"]["map"].split("/")[-1], "comps", nc, "tri", tri, "pred", pred, "cert", [lb, ub], tag, "OK" if good else "MISMATCH")
    ok += good; bad += not good
print("consistent", ok, "mismatch", bad)
