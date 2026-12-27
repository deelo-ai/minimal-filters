import json, random, sys
from mymin2 import check_value
def heading(nx, ny):
    if abs(nx) >= abs(ny): return "E" if nx > 0 else "W"
    return "S" if ny > 0 else "N"
def build(g, sens, seed=0):
    rooms = [r["id"] for r in g["rooms"]]; nd = len(g["doors"])
    silent = set(); base = sens
    if sens.startswith("idP@"):
        q = float(sens[4:]); rng = random.Random(seed)
        inst = set(rng.sample(range(nd), max(0, round(q * nd)))); silent = set(range(nd)) - inst; base = "id"
    cat = {r["id"]: r.get("cat") for r in g["rooms"]}
    # closure
    adj = {r: set() for r in rooms}
    for k, e in enumerate(g["doors"]):
        if k in silent: adj[e["a"]].add(e["b"]); adj[e["b"]].add(e["a"])
    def clo(r):
        S = {r}; st = [r]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in S: S.add(y); st.append(y)
        return S
    tr = set()
    for k, e in enumerate(g["doors"]):
        if k in silent: continue
        for u, v, h in ((e["a"], e["b"], heading(e["nx"], e["ny"])), (e["b"], e["a"], heading(-e["nx"], -e["ny"]))):
            y = {"id": "d%d" % k, "compass": h, "cat": cat[v], "ccompass": h + ":" + str(cat[v])}[base]
            for w in clo(v): tr.add((u, y, w))
    return rooms, tr
if __name__ == "__main__":
    seed, N = int(sys.argv[1]), int(sys.argv[2])
    rows = [json.loads(l) for l in open("../csv/he.jsonl")]
    rows = [r for r in rows if r["spec"]["task"] == "room" and r.get("u_lb") == r.get("u_ub") and r.get("l_lb") == r.get("l_ub") and r.get("u_lb") is not None]
    random.seed(seed); sample = random.sample(rows, N)
    bad = 0
    for r in sample:
        g = json.load(open(r["spec"]["map"]))
        rooms, tr = build(g, r["spec"]["sens"], r["spec"].get("seed", 0))
        col = {v: {v} for v in rooms}
        for task, key in (("U", "u_lb"), ("L", "l_lb")):
            reach, a, b = check_value(rooms, tr, col, task, r[key])
            ok = a and not b and (reach == r["reach"])
            print("row", r["spec"]["sens"], task, r[key], reach, a, b, flush=True)
            if not ok: bad += 1; print("MISMATCH", r["spec"], task, r[key], "reach", reach, r["reach"], "SAT@k", a, "SAT@k-1", b, flush=True)
    print("checked", N, "rows; bad", bad)
