"""Medium instances: lazymin (3 configs) vs repository sat_min_det; witness checked by my own checker."""
import sys, random
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from cross import to_F, my_check
from mybrute import determinise
from minimize import sat_min_det
import lazymin
def rand3(rng):
    n = rng.randint(12, 30); A = rng.choice([2, 3]); NC = rng.choice([2, 3, 4])
    succ = [[frozenset(rng.sample(range(n), rng.choice([0,1,1,1,2,2,3]))) for a in range(A)] for v in range(n)]
    col = [frozenset({rng.randrange(NC)} | ({rng.randrange(NC)} if rng.random() < 0.15 else set())) for v in range(n)]
    V0 = frozenset(rng.sample(range(n), rng.randint(1, 3)))
    return n, A, succ, col, V0, NC
bad = tested = 0
s0 = int(sys.argv[1]); N = int(sys.argv[2])
for i in range(s0, s0 + N):
    inst = rand3(random.Random(31337 + i))
    sets, d, cm = determinise(*inst[:5])
    if len(sets) > 500: continue
    F = to_F(*inst)
    ref = sat_min_det(F, time_limit=15)
    if not ref.optimal: continue
    tested += 1
    res = []
    for kw in (dict(), dict(det_budget=0, seed=4), dict(symmetry="bfs", verifier="antichain", seed=16)):
        r = lazymin.solve(F, time_limit=25, **kw)
        ok = r.witness is not None and my_check(F, *inst[:5], r.witness[0], r.witness[1], lazymin.BitFilter(F))
        res.append((r.lb, r.ub, r.min))
        if (r.min is not None and r.min != ref.size) or r.lb > ref.size or (r.ub is not None and r.ub < ref.size) or (r.ub is not None and not ok):
            bad += 1; print("MISMATCH", i, kw, r.lb, r.ub, r.min, "ref", ref.size, ok, flush=True)
    print("inst", i, "det", len(sets), "ref", ref.size, res, flush=True)
print("tested", tested, "bad", bad)
