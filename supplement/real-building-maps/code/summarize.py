"""Flatten result jsonl files + graph invariants into CSVs.
python3 -I summarize.py OUT.csv IN.jsonl..."""
import csv, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")]
import regions, graphinv
cache = {}


def ginv(spec):
    key = (spec["src"], spec["map"])
    if key not in cache:
        g = regions.load_ipa(spec["map"])[0] if spec["src"] == "ipa" else json.load(open(spec["map"]))
        cache[key] = graphinv.invariants(g)
    return cache[key]


rows = []
for f in sys.argv[2:]:
    for l in open(f):
        r = json.loads(l)
        s = r["spec"]
        row = dict(src=s["src"], map=(s["map"] if s["src"] == "ipa" else os.path.basename(s["map"]).replace(".json", "")[:12]), sens=s["sens"],
                   task=s.get("task", "room"), seed=s.get("seed", ""))
        row.update({("g_" + k): v for k, v in ginv(s).items()})
        if "error" in r:
            row["error"] = r["error"][:60].replace("\n", " ")
        for k in ["n", "nd", "Y", "C", "reach", "maxbel", "nsing", "u_lb", "u_ub", "u_t", "l_lb", "l_ub", "l_t"]:
            row[k] = r.get(k, "")
        row["u_opt"] = int(r.get("u_lb") is not None and r.get("u_lb") == r.get("u_ub"))
        row["l_opt"] = int(r.get("l_lb") is not None and r.get("l_lb") == r.get("l_ub"))
        rows.append(row)
keys = list(dict.fromkeys(k for r in rows for k in r))
with open(sys.argv[1], "w", newline="") as fh:
    w = csv.DictWriter(fh, keys)
    w.writeheader()
    w.writerows(rows)
print(len(rows), "rows ->", sys.argv[1])
