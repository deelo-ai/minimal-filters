"""Per-map markdown table (ipa, room task) from csv/fig1_ipa_overview.csv; and memory table."""
import csv, statistics as st, math
import os
B = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../csv/")
rows = list(csv.DictReader(open(B + "fig1_ipa_overview.csv")))


def c(r, k):
    if r is None:
        return "-"
    if r.get("error"):
        return "crash"
    lb, ub = r[k + "_lb"], r[k + "_ub"]
    return lb if lb == ub else f"[{lb},{ub or '-'}]"


maps = list(dict.fromkeys(r["map"] for r in rows))
sens = ["id", "compass", "place", "pcompass", "idP@0.5"]
print("| map | kind | n | doors | tri | " + " | ".join(f"{s}: reach / U / L" for s in sens) + " |")
print("|" + "---|" * (5 + len(sens)))
for m in maps:
    get = lambda s: next((r for r in rows if r["map"] == m and r["sens"] == s and r["task"] == "room" and r["seed"] in ("", "0")), None)
    r0 = next(r for r in rows if r["map"] == m and not r.get("error"))
    kind = "scan" if "scan" in m else "plan"
    cells = []
    for s in sens:
        r = get(s)
        cells.append("crash" if (r is None or r.get("error")) else f"{r['reach']} / {c(r, 'U')} / {c(r, 'L')}")
    print(f"| {m} | {kind} | {r0['n']} | {r0['doors']} | {r0['triangles']} | " + " | ".join(cells) + " |")
# memory table (room task, solved U), medians
print()
print("| sensing | inst (U solved) | med n = bitset bits | med ceil(log2 reach) | med ceil(log2 U) | med ceil(log2 L) | med table entries tracker (reach*|Y|) | med table entries U (U*|Y|) |")
print("|---|---|---|---|---|---|---|---|")
for s in sens + ["iddir", "idP@0.25", "idP@0.75"]:
    v = [r for r in rows if r["sens"] == s and r["task"] == "room" and not r.get("error") and r["U_opt"] == "1"]
    if not v:
        continue
    med = lambda k: st.median(float(r[k]) for r in v if r[k] != "")
    te = st.median(int(r["reach"]) * int(r["Y"]) for r in v)
    ue = st.median(int(r["U_ub"]) * int(r["Y"]) for r in v)
    print(f"| {s} | {len(v)} | {med('bits_bitset')} | {med('bits_tracker')} | {med('bits_U')} | {med('bits_L')} | {te} | {ue} |")
