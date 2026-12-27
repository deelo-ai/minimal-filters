# Exact U_det for Figure 1 with the repository SAT minimiser. Run from the repository root: python3 -B papers/src/fig/example_fig1.py
import sys
sys.path.insert(0, "supplement/lib")
from filters import Filter
from minimize import min_det
def F(edges, rooms):
    tau = {}
    for i,(x,y) in enumerate(edges):
        tau.setdefault((x,y), set()).add(i); tau.setdefault((y,x), set()).add(i)
    return Filter(V=rooms, V0=rooms, Y=set(range(len(edges))), tau=tau, C=rooms, c={r:{r} for r in rooms})
for name, E, R in [("K3", [("a","b"),("a","c"),("b","c")], "abc"),
                   ("fig", [("a","b"),("a","c"),("b","c"),("b","d")], "abcd"),
                   ("fig-no2", [("a","b"),("b","c"),("b","d")], "abcd")]:
    r = min_det(F(E, set(R)))
    print(name, r)
