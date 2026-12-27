"""Cross-check certified optima against the repository's independent SAT minimiser
(code/minimize.sat_min_det) on solved instances with small belief spaces."""
import json, sys, time
import analyse
from minimize import sat_min_det
files = sys.argv[1:]
agree = dis = skipped = 0
for f in files:
    for l in open(f):
        r = json.loads(l)
        if "error" in r or r.get("union_clb") is None or r["union_clb"] != r["union_cub"]:
            continue
        if r["reach"] > 40:
            skipped += 1; continue
        F, _ = analyse.build(r["spec"])
        t = time.time()
        m = sat_min_det(F, time_limit=60)
        k = m.size if m.optimal else None
        if k is None:
            skipped += 1; continue
        ok = (k == r["union_clb"])
        agree += ok; dis += (not ok)
        if not ok:
            print("DISAGREE", r["spec"], r["union_clb"], k, m)
print(json.dumps({"agree": agree, "disagree": dis, "skipped_large": skipped}))
