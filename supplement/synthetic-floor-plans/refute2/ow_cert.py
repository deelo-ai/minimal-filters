import sys, json
import os
sys.path[:0] = ['.', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')]
import bsp, worlds, analyse
w = bsp.random_building(8, 4, 3, 0.3, 0.0)
print("\n".join(w.grid))
for tag, ww in [("base", w)] + [(f"door{i}{f}", worlds._with_doors(w, {i: {("E", True): ">", ("E", False): "<", ("S", True): "v", ("S", False): "^"}[(dd[5], f)]}, "_x", keep_types=True)) for i, f in [(4, True)] for dd in [w.doors[[d[0] for d in w.doors].index(i)]]]:
    F = ww.filter('type', 'room', 'all')
    r = analyse.certified_min(F, f"cert_{tag}", 60)
    print(tag, r['checker'])
    if tag != 'base': print("\n".join(ww.grid))
