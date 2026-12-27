"""python3 -I grid_run.py OUTDIR MAP MODE CELL_M TL : grid robot on an ipa map; one JSON line."""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver"), os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")]
import regions, grid, analyse_real
out, m, mode, cm, tl = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), float(sys.argv[5])
g, lab = regions.load_ipa(m)
cells = grid.coarsen(lab, g["res"], cm)
F = grid.grid_filter(cells, mode)
res = dict(spec=dict(map=m, mode=mode, cell=cm, flags=(sys.argv[6] if len(sys.argv) > 6 else "u")), cells=len(cells), rooms=len(set(cells.values())), Y=len(F.Y))
t0 = time.time()
try:
    L, delta, Ys = analyse_real.beliefs(F, cap=200000)
    res["reach"] = len(L); res["nsing_room"] = sum(1 for S in L if len({cells[c] for c in S}) == 1)
    res["t_det"] = round(time.time() - t0, 2)
except MemoryError:
    res["reach"] = ">200000"
    print(json.dumps(res)); sys.exit()
from reduce import bisim_quotient
G, _ = bisim_quotient(F)
res["bisim"] = len(G.V)
try:
    res["reach_q"] = len(analyse_real.beliefs(G, cap=200000)[0])
except MemoryError:
    res["reach_q"] = ">200000"
flags = sys.argv[6] if len(sys.argv) > 6 else "u"
if "u" in flags:
    r = analyse_real.certified(F, out + "/u", tl)
    res.update({"u_" + k: v for k, v in r.items()})
if "l" in flags:
    lab_of = lambda S: ("r%d" % cells[next(iter(S))]) if len({cells[c] for c in S}) == 1 else "?"
    Dt = analyse_real.det_filter(L, delta, Ys, lab_of)
    r = analyse_real.certified(Dt, out + "/l", tl)
    res.update({"l_" + k: v for k, v in r.items()})
print(json.dumps(res), flush=True)
