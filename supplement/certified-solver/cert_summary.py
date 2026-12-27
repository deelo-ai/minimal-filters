"""Summarise certs/*.jsonl produced by certify_all.py.  python3 cert_summary.py"""
import json, glob, re, statistics as st
rows = []
for p in sorted(glob.glob("certs/*.jsonl")):
    rows += [json.loads(l) for l in open(p) if l.strip()]
print("| suite | n | solver optimal | certified optimal | certified lb = solver lb | checker errors | median sample/discovered | median cert size (KB) | max check time (s) |")
print("|---|---|---|---|---|---|---|---|---|")
tot = [0] * 5
for s in ["lit", "box", "e2", "nuis", "sso", "hyp", "loc", "ring"]:
    R = [r for r in rows if r["inst"][0] in ({"lit": ("lit", "lemma8"), "box": ("box", "boxc")}.get(s, (s,)))]
    if not R: continue
    opt = sum(1 for r in R if r.get("opt"))
    cert = lbeq = err = 0
    ratio, size, tch = [], [], []
    for r in R:
        m = re.match(r"CERTIFIED\s+(\d+) <= min\(F\) <= (\S+)", r.get("checker", ""))
        if not m:
            err += 1; continue
        lb, ub = int(m.group(1)), m.group(2)
        cert += (ub != "inf" and int(ub) == lb)
        lbeq += lb == r["lb"]
        ratio.append(r["T"] / r["disc"]); size.append(r["cert_bytes"] / 1024); tch.append(r["t_check"])
    print(f"| {s} | {len(R)} | {opt} | {cert} | {lbeq} | {err} | {st.median(ratio):.3f} | {st.median(size):.0f} | {max(tch):.1f} |")
    for i, v in enumerate((len(R), opt, cert, lbeq, err)): tot[i] += v
print(f"| total | {tot[0]} | {tot[1]} | {tot[2]} | {tot[3]} | {tot[4]} | | | |")
bad = [r for r in rows if not re.match(r"CERTIFIED", r.get("checker", ""))]
for r in bad: print("NOT CERTIFIED:", r["inst"], str(r.get("checker", r.get("error")))[:200])
low = [r for r in rows if re.match(r"CERTIFIED", r.get("checker", "")) and int(re.match(r"CERTIFIED\s+(\d+)", r["checker"]).group(1)) < r["lb"]]
for r in low: print("lb not fully certified:", r["inst"], r["lb"], r["checker"])
