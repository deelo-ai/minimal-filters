"""Compare real ipa room graphs with their degree-preserving rewirings (round-3 control).
    python3 -I control_cmp.py"""
import json, statistics as st, collections
import os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../csv/")
real = {}
for l in open(D + "ipa.jsonl"):
    r = json.loads(l); s = r["spec"]
    if s.get("task") == "room" and s["sens"] in ("id", "place", "idP@0.5") and s.get("seed", 0) == 0:
        real[(s["map"], s["sens"])] = r
for l in open(D + "ipa_long.jsonl"):
    r = json.loads(l); s = r["spec"]
    if s.get("task") == "room" and (s["map"], s["sens"]) in real and r.get("u_lb") is not None:
        real[(s["map"], s["sens"])] = r
ctl = collections.defaultdict(list)
for l in open(D + "control.jsonl"):
    r = json.loads(l); s = r["spec"]
    ctl[(s["orig"], s["sens"])].append(r)
def cert(r, t): return r.get(t + "_lb") is not None and r.get(t + "_lb") == r.get(t + "_ub")
def fmt(r, t):
    if not isinstance(r.get("reach"), int): return "-"
    lb, ub = r.get(t + "_lb"), r.get(t + "_ub")
    return str(lb) if cert(r, t) else f"[{lb},{ub}]"
print("| map | sens | real reach/U/L (t_U s) | rewired reach/U/L (3 seeds) |")
print("|---|---|---|---|")
agg = collections.defaultdict(lambda: collections.Counter())
for (m, sens), rr in sorted(ctl.items()):
    r = real.get((m, sens))
    rs = "; ".join(f"{x.get('reach')}/{fmt(x,'u')}/{fmt(x,'l')}" for x in rr)
    rv = f"{r.get('reach')}/{fmt(r,'u')}/{fmt(r,'l')} ({r.get('u_t')})" if r else "-"
    print(f"| {m} | {sens} | {rv} | {rs} |")
    for x in rr:
        a = agg[sens]; a["ctl"] += 1; a["ctl_u"] += cert(x, "u"); a["ctl_l"] += cert(x, "l")
        if isinstance(x.get("reach"), int) and r and isinstance(r.get("reach"), int):
            a["pairs"] += 1; a["ctl_reach_sum"] += x["reach"]; a["real_reach_sum"] += r["reach"]
            if cert(x, "u") and cert(r, "u"):
                a["both_u"] += 1; a["ctl_u_sum"] += x["u_lb"]; a["real_u_sum"] += r["u_lb"]
                a["ctl_u_gt_real"] += x["u_lb"] > r["u_lb"]; a["ctl_u_lt_real"] += x["u_lb"] < r["u_lb"]
    if r:
        agg[sens]["real"] += 1; agg[sens]["real_u"] += cert(r, "u"); agg[sens]["real_l"] += cert(r, "l")
print()
# graph invariants: components, triangles, Theorem-3 prediction for id (loop-free)
import itertools
def inv(g):
    R = [r["id"] for r in g["rooms"]]; adj = {r: set() for r in R}
    for e in g["doors"]:
        if e["a"] != e["b"]: adj[e["a"]].add(e["b"]); adj[e["b"]].add(e["a"])
    seen, comps = set(), []
    for r in R:
        if r in seen: continue
        st_, C = [r], {r}; seen.add(r)
        while st_:
            x = st_.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); C.add(y); st_.append(y)
        comps.append(C)
    tri = sum(1 for a in R for b in adj[a] if b > a for c in adj[a] & adj[b] if c > b)
    N = sum(len(C) for C in comps if len(C) >= 3) + sum(1 for C in comps if len(C) == 2)
    return len(comps), tri, max(1, N)
sys_regions = None
import sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "."))
import regions
print("| map | real: comps/triangles/Thm3 pred | rewired seeds: comps/triangles/Thm3 pred |")
print("|---|---|---|")
tot = collections.Counter()
for m in sorted({k[0] for k in ctl}):
    g, _ = regions.load_ipa(m)
    a = inv(g)
    bs = [inv(json.load(open(f"{os.path.dirname(os.path.abspath(__file__))}/../specs/control/{m}_rw{k}.json"))) for k in range(3)]
    print(f"| {m} | {a} | {bs} |")
    tot["real_tri"] += a[1]; tot["rw_tri"] += sum(b[1] for b in bs) / 3
    tot["real_trifree"] += a[1] == 0; tot["rw_trifree"] += sum(b[1] == 0 for b in bs) / 3
    tot["real_conn"] += a[0] == 1; tot["rw_conn"] += sum(b[0] == 1 for b in bs) / 3
print(dict(tot))
for s, a in agg.items():
    print(s, dict(a))
