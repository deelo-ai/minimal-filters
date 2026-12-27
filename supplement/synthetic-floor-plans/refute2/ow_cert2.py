import sys, json
import os
sys.path[:0] = ['.', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')]
import bsp, worlds, analyse
rooms, seed, types, door, fwd = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5] == 'T'
w = bsp.random_building(rooms, seed, types, 0.3, 0.0)
dd = [d for d in w.doors if d[0] == door][0]
ch = {("E", True): ">", ("E", False): "<", ("S", True): "v", ("S", False): "^"}[(dd[5], fwd)]
w2 = worlds._with_doors(w, {door: ch}, "_x", keep_types=True)
print("\n".join(w.grid)); print(); print("\n".join(w2.grid))
for tag, ww in (("base", w), ("oneway", w2)):
    F = ww.filter('type', 'room', 'all')
    L, delta, Ys = analyse.beliefs(F)
    r = analyse.certified_min(F, f"cert_{rooms}_{seed}_{door}{fwd}_{tag}", 60)
    print(tag, "n", len(F.V), "reach", len(L), r['checker'])
