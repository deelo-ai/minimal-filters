"""Convert result JSONL files to figure-ready CSV: python3 tocsv.py OUT.csv IN1.jsonl [IN2 ...]"""
import csv
import json
import math
import sys

KEYS = ["kind", "name", "map", "rooms", "seed", "types", "loops", "oneway", "nseg", "pseed",
        "closed", "oneway_beams", "m", "agents", "V0", "corridor", "cseed", "actions", "sensor",
        "sensing", "task"]
COLS = ["exp"] + KEYS + ["n", "doors", "Y", "C", "bisim", "reach", "reach_q", "maxbel",
                         "n_singleton", "moore", "exact_lb", "exact_ub", "mon_lb", "mon_ub", "union_lb", "union_ub",
                         "solved", "union_t", "exact_t", "bits_naive", "bits_min_ub",
                         "ratio_reach_over_min_ub", "error"]
rows = []
for f in sys.argv[2:]:
    exp = f.split("/")[-1].replace(".jsonl", "")
    for l in open(f):
        r = json.loads(l)
        s = r["spec"]
        row = {"exp": exp}
        for k in KEYS:
            row[k] = s.get(k, "")
        if "error" in r or r.get("reach") == ">cap":
            row["error"] = r.get("error", "belief cap")[-80:].replace("\n", " ")
            rows.append(row)
            continue
        for k in ["n", "doors", "Y", "C", "bisim", "reach", "reach_q", "maxbel", "moore"]:
            row[k] = r.get(k, "")
        row["n_singleton"] = round(r["singleton"] * r["reach"])
        row["exact_lb"], row["exact_ub"] = r.get("exact_clb", ""), r.get("exact_cub", "")
        row["union_lb"], row["union_ub"] = r.get("union_clb", ""), r.get("union_cub", "")
        row["mon_lb"], row["mon_ub"] = r.get("mon_clb", ""), r.get("mon_cub", "")
        row["solved"] = int(row["union_lb"] not in ("", None) and row["union_lb"] == row["union_ub"])
        row["union_t"], row["exact_t"] = r.get("union_t", ""), r.get("exact_t", "")
        row["bits_naive"] = round(math.log2(r["reach"]), 2)
        if row["union_ub"] not in ("", None) and row["union_ub"] > 0:
            row["bits_min_ub"] = round(math.log2(row["union_ub"]), 2)
            row["ratio_reach_over_min_ub"] = round(r["reach"] / row["union_ub"], 2)
        row["error"] = ""
        rows.append(row)
with open(sys.argv[1], "w", newline="") as fh:
    w = csv.DictWriter(fh, COLS)
    w.writeheader()
    for row in rows:
        w.writerow(row)
print(len(rows), "rows ->", sys.argv[1])
