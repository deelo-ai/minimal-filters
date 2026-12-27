"""Does the final UNSAT certificate T* re-derive all incompatibilities it relies on?"""
import sys, random
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import lazymin
from cross import to_F
from cross2 import rand2
rec = []
orig = lazymin.Lazy.query
def q(self, k, deadline=None, conflicts=None, functional=False):
    st, W = orig(self, k, deadline, conflicts, functional)
    if st == "UNSAT" and not functional:
        T = list(self.T); Ts = set(T)
        adj = lazymin.incompatible_pairs(self.reg, T, Ts)
        pos = {s: i for i, s in enumerate(T)}
        cl = self.gclique if len(self.gclique) > len(self.tclique()[0]) else self.tclique()[0]
        missing = [(a, b) for i, a in enumerate(cl) for b in cl[i+1:] if not (adj[pos[a]] >> pos[b]) & 1]
        rec.append((k, len(T), len(cl), len(missing)))
    return st, W
lazymin.Lazy.query = q
cnt = bad = 0
for i in range(150):
    rng = random.Random(55 + i)
    F = to_F(*rand2(rng))
    rec.clear()
    r = lazymin.solve(F, time_limit=20)
    if rec:
        cnt += 1
        last = rec[-1]
        if last[3]:
            bad += 1
            if bad <= 8: print("instance", i, "min", r.min, "last UNSAT (k,|T|,|clique|,#clique pairs not witnessed in T*)", last, flush=True)
print("instances with an UNSAT-derived lb:", cnt, " of which certificate relies on outside-T* incompatibility:", bad)
