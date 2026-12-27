"""For every kept certificate under runs/<batch>/<hash>/{u,l}: which claim certified the lower
bound (clique / sat / chrom) and whether all clique witnesses are the empty string (pairwise
disjoint colour sets = the L1 bound).  python3 -I certstats.py runs/ipa csv/ipa.jsonl OUT.csv"""
import csv, hashlib, json, os, sys
runs, jl, outp = sys.argv[1], sys.argv[2], sys.argv[3]
rows = []
for l in open(jl):
    r = json.loads(l)
    if "error" in r:
        continue
    key = json.dumps(r["spec"], sort_keys=True)
    d = os.path.join(runs, hashlib.md5(key.encode()).hexdigest()[:12])
    for part in ("u", "l"):
        p = os.path.join(d, part, "cert.json")
        if not os.path.exists(p):
            continue
        c = json.load(open(p))
        pairs = {(i, j): w for i, j, w in c["pairs"]}
        kinds = [cl["type"] for cl in c["claims"]]
        lbkind = "none"
        cl_size = 0
        eps = None
        for cl in c["claims"]:
            if cl["type"] == "clique":
                m = cl["members"]
                cl_size = len(m)
                eps = all(len(pairs.get((min(a, b), max(a, b)), [0])) == 0 for x, a in enumerate(m) for b in m[x + 1:])
        lb = r.get(part + "_lb")
        if "sat" in kinds:
            lbkind = "sat"
        elif "chrom" in kinds:
            lbkind = "chrom"
        elif "clique" in kinds:
            lbkind = "clique"
        rows.append(dict(map=r["spec"]["map"], sens=r["spec"]["sens"], task=r["spec"].get("task"),
                         seed=r["spec"].get("seed", ""), part=part, lb=lb, ub=r.get(part + "_ub"),
                         lbkind=lbkind if (lb or 0) > max(1, cl_size) else ("clique" if cl_size else "trivial"),
                         clique=cl_size, clique_eps=eps))
with open(outp, "w", newline="") as fh:
    w = csv.DictWriter(fh, list(rows[0]))
    w.writeheader(); w.writerows(rows)
import collections
c = collections.Counter((r["part"], r["lbkind"], r["clique_eps"]) for r in rows if r["lb"] == r["ub"])
print(sorted(c.items(), key=str))
