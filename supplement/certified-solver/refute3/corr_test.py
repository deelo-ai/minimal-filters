"""Is the coupled-nuisance corridor win due to laziness, or to a slow baseline?
Plain full determinisation + own relational SAT (no clique, no symmetry breaking)."""
import sys, time
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "."), os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."), os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")]
import runner, lazymin, indep
spec = eval(sys.argv[1])
F = runner.build(spec)
bf = lazymin.BitFilter(F)
inst = (bf.n, bf.A, bf.NC, bf.succ, bf.col, bf.init)
t = time.time(); D = indep.det(inst); print("info states", len(D[0]), "det time %.1f" % (time.time()-t), flush=True)
for k in [int(x) for x in sys.argv[2:]]:
    t = time.time(); r = indep.sat_k(D, bf.A, bf.NC, k); print("k", k, "SAT" if r else "UNSAT", "%.1fs" % (time.time()-t), flush=True)
