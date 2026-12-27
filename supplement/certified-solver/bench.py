"""Benchmark driver: python3 bench.py SUITE METHOD CAP PAR > out.jsonl"""
import sys, json
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '.'))
from runner import run
from multiprocessing.pool import ThreadPool

def suite(name):
    S = []
    if name == "box":
        for l in (1, 2, 3):
            for t in (0, 1, 2):
                if l == 3 and t == 2: continue
                for s in range(2):
                    S.append(("box", [l, t, s]))
        for l, t, n in [(3, 0, 5), (3, 1, 5), (3, 0, 7), (3, 1, 7), (2, 0, 3), (2, 1, 3)]:
            S.append(("boxc", [l, t, n]))
    elif name == "e2":
        S = [("e2", [n, s]) for n in (14, 16, 18, 20) for s in range(12)]
    elif name == "lit":
        import instances as I
        S = [("lit", [k]) for k in list(I.lit_and_paper()) + list(I.lit_extra())]
        S += [("lemma8", [n, s]) for n in (10, 20, 30, 40) for s in range(3)]
    elif name == "nuis":
        for base in ["fig1", "corr", "e2_14_4", "e2_16_0", "e2_16_2", "fig3a", "box_2_1_0"]:
            for n in (8, 16, 24):
                for pd in (0.0, 0.05, 0.15):
                    S.append(("nuis", [base, n, 0, 0.5, pd]))
    elif name == "sso":
        for nw in (4, 8, 16, 32):
            for ns in (10, 20, 40):
                for sd in range(3):
                    S.append(("sso", [nw, ns, sd]))
    elif name == "hyp":
        for r in (2, 3):
            for m in (3, 4, 5):
                for n in (10, 20, 40):
                    for s in range(3):
                        S.append(("hyp", [r, m, n, s]))
    elif name == "loc":
        for mp in ["corridor", "ring", "two_rooms", "office_small", "office"]:
            for slip in (False, True):
                for task in ["room", "in:A", "hazard"]:
                    if task == "hazard" and mp not in ("office", "office_small"): continue
                    S.append(("loc", [mp, slip, task]))
    elif name == "ring":
        for m in (3, 4, 5, 6, 7):
            for ag in (2, 3):
                for t in ("together", "count0"):
                    if m ** ag > 400: continue
                    S.append(("ring", [m, ag, t]))
    return S

if __name__ == "__main__":
    name, meth, cap, par = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
    def go(sp): return sp, run(tuple(sp), meth, cap)
    with ThreadPool(par) as p:
        for sp, r in p.imap(go, suite(name)):
            print(json.dumps({"inst": sp, "method": meth, "cap": cap, **r}), flush=True)
