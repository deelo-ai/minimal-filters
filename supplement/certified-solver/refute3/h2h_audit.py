import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from summarize2 import load
tot = dict(blb=0, blb_vs_none=0, bub=0, bub_vs_none=0, ol=0, ol_baseline_status={}, ol_min={})
for s in ["lit", "box", "nuis", "e2", "hyp", "loc", "ring", "sso"]:
    for k, row in load(s).items():
        L = row.get("lazy") or {}
        bs = [row.get(m) or {} for m in ("detsat", "detsat_bisim")]
        lbs = [b.get("lb") for b in bs if b.get("lb")]
        ubs = [b.get("ub") for b in bs if b.get("ub") is not None]
        ll, lu = L.get("lb") or 0, L.get("ub")
        if ll > max(lbs + [0]):
            tot["blb"] += 1; tot["blb_vs_none"] += (not lbs)
        if lu is not None and (not ubs or lu < min(ubs)):
            tot["bub"] += 1; tot["bub_vs_none"] += (not ubs)
        sl = L.get("min") is not None; sb = any(b.get("min") is not None for b in bs)
        if sl and not sb:
            tot["ol"] += 1
            st = tuple(sorted(set(("timeout" if b.get("timeout") else ("oom" if b.get("error") or b.get("crash") else ("lb%s-ub%s" % (b.get("lb"), b.get("ub")) if b else "notrun"))) for b in bs)))
            print(s, k, "lazy min", L["min"], "t", L.get("seconds_solve"), "baseline:", st, "det" , [b.get("det") for b in bs])
print(tot)
