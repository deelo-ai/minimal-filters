"""Head-to-head lazy vs eager from res2/ (identical conditions). python3 compare2.py"""
import json, glob, os, statistics as st
SU = ["lit", "box", "e2", "nuis", "sso", "hyp", "loc", "ring"]
def load(s, m):
    p = f"res2/{s}_{m}.jsonl"
    if not os.path.exists(p): p = f"res2/{s}_{m}.tmp"
    if not os.path.exists(p): return {}
    return {json.dumps(r["inst"]): r for r in map(json.loads, open(p))}
def solved(r): return r is not None and r.get("min") is not None and r.get("seconds", 1e9) <= 60.0 and not r.get("error")
def died(r): return r is None or r.get("timeout") or r.get("error") or str(r.get("stage", "")).startswith("det") or r.get("stage") == "k1-timeout"
tot = dict(n=0, L=0, E=0, both=0, Lonly=[], Eonly=[], lbL=0, lbE=0, ubL=0, ubE=0, ratios=[])
print("| suite | n | lazy solved | eager solved | lazy only | eager only | lb lazy>eager / < (both have bounds) | ub lazy<eager / > |")
print("|---|---|---|---|---|---|---|---|")
for s in SU:
    L, E = load(s, "lazy"), load(s, "eager")
    keys = [k for k in L if k in E]
    if not keys: continue
    row = dict(n=len(keys), L=0, E=0, lo=[], eo=[], lb=[0, 0], ub=[0, 0])
    for k in keys:
        a, b = L[k], E[k]
        sa, sb = solved(a), solved(b)
        row["L"] += sa; row["E"] += sb
        if sa and sb:
            tot["ratios"].append(a["seconds"] / max(b["seconds"], 1e-3))
            assert a["min"] == b["min"], ("DISAGREE", k, a["min"], b["min"])
        if sa and not sb:
            row["lo"].append((k, a["min"], "eager died (" + str(b.get("stage") or ("timeout" if b.get("timeout") else b.get("error", "?")))[:30] + ")" if died(b) else "search"))
        if sb and not sa:
            row["eo"].append((k, b["min"], "lazy " + ("timeout" if a.get("timeout") else str(a.get("error", "unsolved"))[:30])))
        if not (sa and sb):
            la, lb_ = a.get("lb"), b.get("lb")
            if la is not None and lb_ is not None and not a.get("timeout") and not b.get("timeout") and not died(b):
                row["lb"][0] += la > lb_; row["lb"][1] += la < lb_
            ua, ub_ = a.get("ub"), b.get("ub")
            if ua is not None and ub_ is not None:
                row["ub"][0] += ua < ub_; row["ub"][1] += ua > ub_
    print(f"| {s} | {row['n']} | {row['L']} | {row['E']} | {len(row['lo'])} | {len(row['eo'])} | {row['lb'][0]} / {row['lb'][1]} | {row['ub'][0]} / {row['ub'][1]} |")
    for k in ("n", "L", "E"): tot[k] += row[k]
    tot["Lonly"] += row["lo"]; tot["Eonly"] += row["eo"]
print(f"\nTOTAL n={tot['n']} lazy={tot['L']} eager={tot['E']}  lazy-only={len(tot['Lonly'])} eager-only={len(tot['Eonly'])}")
r = sorted(tot["ratios"])
if r: print(f"time ratio lazy/eager on {len(r)} instances solved by both: median {st.median(r):.2f}, quartiles {r[len(r)//4]:.2f} / {r[3*len(r)//4]:.2f}; lazy faster on {sum(x<1 for x in r)}")
print("\nlazy-only:"); [print("  ", x) for x in tot["Lonly"]]
print("eager-only:"); [print("  ", x) for x in tot["Eonly"]]
