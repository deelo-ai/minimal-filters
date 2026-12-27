"""Grouped summaries of the benchmark CSV (prints markdown tables).
python3 summarize.py csv/all.csv"""
import csv
import statistics as st
import sys
from collections import defaultdict

rows = [r for r in csv.DictReader(open(sys.argv[1]))]


def num(x):
    try:
        return float(x)
    except Exception:
        return None


def group(filt, keyf, title):
    g = defaultdict(list)
    for r in rows:
        if r["error"] or not filt(r):
            continue
        g[keyf(r)].append(r)
    print(f"\n### {title}\n")
    print("| group | instances | solved | median n | median reach | max reach | median min (solved) "
          "| median reach/min_ub | median lb/n | median union t (s) |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for k in sorted(g, key=lambda x: str(x)):
        L = g[k]
        sol = [r for r in L if r["solved"] == "1"]
        med = lambda xs: (round(st.median(xs), 2) if xs else "-")
        print(f"| {k} | {len(L)} | {len(sol)} | {med([num(r['n']) for r in L])} | "
              f"{med([num(r['reach']) for r in L])} | {int(max(num(r['reach']) for r in L))} | "
              f"{med([num(r['union_ub']) for r in sol])} | "
              f"{med([num(r['ratio_reach_over_min_ub']) for r in L if r['ratio_reach_over_min_ub']])} | "
              f"{med([num(r['union_lb']) / num(r['n']) for r in L if r['union_lb']])} | "
              f"{med([num(r['union_t']) for r in L if r['union_t']])} |")


E = lambda *names: (lambda r: r["exp"] in names)
group(E("e3room"), lambda r: (r["rooms"], r["sensing"]), "BSP buildings, task room: by rooms x sensing")
group(lambda r: r["exp"] == "e3room" and r["rooms"] == "12", lambda r: (r["sensing"], r["types"]),
      "BSP 12 rooms, task room: aliasing sweep (detector types) x sensing")
group(E("e3restr"), lambda r: (r["rooms"], r["sensing"]), "BSP buildings, task restricted")
group(E("e6"), lambda r: (r["sensing"], r["oneway"]), "BSP 12 rooms, 3 types: one-way fraction")
group(E("e4"), lambda r: ("ring" if r["closed"] == "True" else "line",
                          r["sensing"] + ("/oneway" if r["oneway_beams"] == "True" else "")),
      "Segmented loop vs corridor (task room), all sizes")
group(E("e4"), lambda r: ("ring" if r["closed"] == "True" else "line", r["sensing"]
                          + ("/oneway" if r["oneway_beams"] == "True" else ""), int(r["nseg"]) >= 10),
      "Segmented loop vs corridor, split nseg<10 / >=10")

# exact-output ladder for coarse tasks
print("\n### Ladder for coarse tasks (restricted / zone): naive -> Moore -> exact(don't-cares) -> union\n")
print("| exp | instances | median reach | median moore | median exact_ub | median union_ub | exact solved | union solved |")
print("|---|---|---|---|---|---|---|---|")
for ex, filt in [("e2 zone/restricted", lambda r: r["exp"] == "e2" and r["task"] in ("zone", "restricted")),
                 ("e3restr", lambda r: r["exp"] == "e3restr")]:
    L = [r for r in rows if not r["error"] and filt(r)]
    med = lambda xs: (round(st.median(xs), 1) if xs else "-")
    print(f"| {ex} | {len(L)} | {med([num(r['reach']) for r in L])} | {med([num(r['moore']) for r in L])} | "
          f"{med([num(r['exact_ub']) for r in L if r['exact_ub']])} | {med([num(r['union_ub']) for r in L if r['union_ub']])} | "
          f"{sum(1 for r in L if r['exact_lb'] and r['exact_lb'] == r['exact_ub'])} | {sum(1 for r in L if r['solved'] == '1')} |")

# conservative monitor vs permissive union, restricted task
print("\n### Restricted room: permissive union answer vs conservative alarm (alarm iff robot MIGHT be in X)\n")
print("| group | instances | median reach | median union min | median monitor min | max monitor min | monitor/reach median | monitor solved |")
print("|---|---|---|---|---|---|---|---|")
un = {(r["kind"], r["name"], r["rooms"], r["seed"], r["types"], r["sensing"]): r for r in rows
      if r["task"] == "restricted" and r["exp"] in ("e3restr", "e2") and not r["error"]}
g = defaultdict(list)
for r in rows:
    if r["exp"] != "e9mon" or r["error"] or not r["mon_ub"]:
        continue
    k = (r["kind"], r["name"], r["rooms"], r["seed"], r["types"], r["sensing"])
    g[(r["kind"] if r["kind"] == "map" else r["rooms"], r["sensing"])].append((r, un.get(k)))
for k in sorted(g, key=str):
    L = g[k]
    med = lambda xs: (round(st.median(xs), 2) if xs else "-")
    print(f"| {k} | {len(L)} | {med([num(a['reach']) for a, b in L])} | "
          f"{med([num(b['union_ub']) for a, b in L if b and b['solved'] == '1'])} | "
          f"{med([num(a['mon_ub']) for a, b in L if a['mon_lb'] == a['mon_ub']])} | "
          f"{max(int(num(a['mon_ub'])) for a, b in L)} | "
          f"{med([num(a['mon_ub']) / num(a['reach']) for a, b in L])} | "
          f"{sum(1 for a, b in L if a['mon_lb'] == a['mon_ub'])} |")

# feasibility frontier
print("\n### Feasibility: solved fraction by belief-space size (all experiments, union semantics)\n")
bins = [(0, 25), (25, 50), (50, 100), (100, 200), (200, 500), (500, 10**9)]
print("| reach range | instances | solved | solved % | median gap ub/lb (unsolved) |")
print("|---|---|---|---|---|")
for lo, hi in bins:
    L = [r for r in rows if not r["error"] and r["reach"] and lo <= num(r["reach"]) < hi and r["union_lb"]
         and r["exp"] != "elong"]
    if not L:
        continue
    sol = sum(1 for r in L if r["solved"] == "1")
    gaps = [num(r["union_ub"]) / num(r["union_lb"]) for r in L if r["solved"] != "1" and r["union_ub"]]
    print(f"| [{lo},{hi}) | {len(L)} | {sol} | {round(100 * sol / len(L))} | "
          f"{round(st.median(gaps), 2) if gaps else '-'} |")
errs = [r for r in rows if r["error"]]
print(f"\nfailures (memory/timeout): {len(errs)}: " + "; ".join(
    f"{r['exp']}:{r['map'] or r['name']}/{r['actions']}/{r['sensor']} -> {r['error'][:40]}" for r in errs))
