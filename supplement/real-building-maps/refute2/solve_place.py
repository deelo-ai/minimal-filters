import json, sys, time
from mymin2 import det, feasible
def place_class(r, deg):
    if r["elong"] >= 3.0 and deg >= 3 or deg >= 6: return "corr"
    a = r["area_m2"]; return "S" if a < 12 else ("M" if a < 30 else "L")
m, sens, task = sys.argv[1], sys.argv[2], sys.argv[3]
g = json.load(open('ipa_graphs/%s.json' % m))
deg = {r["id"]: 0 for r in g["rooms"]}
for e in g["doors"]: deg[e["a"]] += 1; deg[e["b"]] += 1
cls = {r["id"]: place_class(r, deg[r["id"]]) for r in g["rooms"]}
rooms = [r["id"] for r in g["rooms"]]
tr = set()
for k, e in enumerate(g["doors"]):
    for u, v in ((e["a"], e["b"]), (e["b"], e["a"])):
        y = {"id": "d%d" % k, "place": cls[v]}[sens]
        tr.add((u, y, v))
col = {v: ({cls[v]} if task == 'place' else {v}) for v in rooms}
B0, Bs, post, Ys = det(rooms, tr)
outs = sorted({c for v in rooms for c in col[v]})
allowed = lambda B: set().union(*(col[v] for v in B))
print(m, sens, task, 'reach', len(Bs), flush=True)
for k in map(int, sys.argv[4:]):
    t0 = time.time(); r = feasible(k, B0, Bs, post, Ys, allowed, outs)
    print(m, sens, task, 'k', k, 'SAT' if r else 'UNSAT', '%.1fs' % (time.time() - t0), flush=True)
