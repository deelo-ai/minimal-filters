"""Random-topology control (round 3).  For every ipa map write 3 degree-preserving random
rewirings of its room graph (double-edge swaps, no loops; rooms, areas, degrees and hence the
place classes are unchanged) to specs/control/, and a spec file for batch.py.
    python3 -I rewire.py"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regions
BASE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../")
MAPS = ["Freiburg101_scan", "Freiburg52_scan", "Freiburg79_scan", "NLB", "lab_a_scan", "lab_b_scan",
        "lab_c_scan", "lab_d_scan", "lab_f_scan", "lab_intel", "lab_ipa", "office_a", "office_b",
        "office_c", "office_d", "office_e", "office_f", "office_g", "office_h", "office_i"]
os.makedirs(BASE + "specs/control", exist_ok=True)
specs = []
for m in MAPS:
    g, _ = regions.load_ipa(m)
    for seed in range(3):
        rng = random.Random(seed)
        D = [dict(e) for e in g["doors"]]
        for _ in range(20 * len(D)):
            i, j = rng.sample(range(len(D)), 2)
            a, b, c, d = D[i]["a"], D[i]["b"], D[j]["a"], D[j]["b"]
            if rng.random() < 0.5:
                c, d = d, c
            if a == d or c == b:
                continue
            D[i]["a"], D[i]["b"], D[j]["a"], D[j]["b"] = a, d, c, b
        h = dict(g, doors=D, name=f"{m}_rw{seed}")
        p = BASE + f"specs/control/{m}_rw{seed}.json"
        json.dump(h, open(p, "w"), default=float)
        for sens in ["id", "place", "idP@0.5"]:
            specs.append({"src": "graph", "map": p, "sens": sens, "task": "room", "orig": m, "seed": 0})
with open(BASE + "specs/control.jsonl", "w") as f:
    for s in specs:
        f.write(json.dumps(s) + "\n")
print(len(specs), "specs")
