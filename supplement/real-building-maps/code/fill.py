"""Fill the TABLE_* placeholders of README.md from the CSVs (writes README.md in place)."""
import csv, json, os, subprocess, sys
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../")
s = open(R + "README.md").read()
mt = subprocess.run([sys.executable, "-I", R + "code/maptable.py"], capture_output=True, text=True).stdout.strip().split("\n\n")
tab = open(R + "csv/tables.md").read()
he = tab[tab.index("### HouseExpo, task room"):]
g = list(csv.DictReader(open(R + "csv/fig3_grid_contact.csv")))
gl = {(r["map"], r["cell_m"]): r for r in g if r["file"] == "gridL.jsonl"}
lines = ["| map | cell [m] | cells | rooms | reach | U | L |", "|---|---|---|---|---|---|---|"]
for r in g:
    if r["file"] != "grid.jsonl" or r["mode"] != "crash":
        continue
    u = r["U_lb"] if r["U_lb"] == r["U_ub"] else (f"[{r['U_lb']},{r['U_ub']}]" if r["U_lb"] else "-")
    l = gl.get((r["map"], r["cell_m"]))
    lt = "-" if l is None else (l["L_lb"] if l["L_lb"] == l["L_ub"] and l["L_lb"] else (f"[{l['L_lb']},{l['L_ub']}]" if l["L_lb"] else ("err" if l["error"] else "-")))
    lines.append(f"| {r['map']} | {r['cell_m']} | {r['cells']} | {r['rooms']} | {r['reach']} | {u} | {lt} |")
s = s.replace("TABLE_IPA", mt[0]).replace("TABLE_MEM", mt[1]).replace("TABLE_HE", he).replace("TABLE_GRID", "\n".join(lines))
lr = []
if os.path.exists(R + "csv/ipa_long.jsonl"):
    for l in open(R + "csv/ipa_long.jsonl"):
        r = json.loads(l); sp = r["spec"]
        f = lambda k: ("crash: " + r["error"][:40]) if "error" in r else (str(r.get(k + "_lb")) if r.get(k + "_lb") == r.get(k + "_ub") else f"[{r.get(k + '_lb')},{r.get(k + '_ub')}]")
        lr.append(f"| {sp['map']} | {sp['sens']} | {r.get('reach', '-')} | {f('u')} | {f('l')} |")
s = s.replace("LONGRUN", ("\n\n| map | sensing | reach | U (300 s) | L (300 s) |\n|---|---|---|---|---|\n" + "\n".join(lr) + "\n") if lr else "not completed in the session")
open(R + "README.md", "w").write(s)
print("filled")
