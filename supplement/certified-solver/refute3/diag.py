import random, sys, time, faulthandler
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "."))
import indep, lazymin
faulthandler.dump_traceback_later(int(sys.argv[3]), exit=True)
for i in range(int(sys.argv[1]), int(sys.argv[2])):
    rng = random.Random(i); inst = indep.gen(rng); D = indep.det(inst)
    t = time.time(); print(i, "n", inst[0], "A", inst[1], "NC", inst[2], "det", len(D[0]), flush=True)
    if len(D[0]) > 400: continue
    m = indep.my_min(D, inst[1], inst[2]); print("  my_min", m, "%.1f" % (time.time()-t), flush=True)
    for kw in (dict(), dict(det_budget=0), dict(symmetry="bfs"), dict(verifier="antichain", det_budget=0)):
        t = time.time(); n, A, NC, succ, col, init = inst
        bf = lazymin.BitFilter(n=n, syms=list(range(A)), colours=list(range(NC)), succ=succ, col=col, init=init)
        r = lazymin.solve(bf=bf, **kw); print("  ", kw, r["lb"], r["ub"], "%.1f" % (time.time()-t), flush=True)
