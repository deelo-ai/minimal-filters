"""Cover greedy on instances whose determinisation is NOT explored (lazy registry)."""
import sys, time
import os
sys.path[:0]=[os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'),os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../lib')]
import runner
from lazymin import *
from cover_greedy import cover_greedy
from reduce import bisim_quotient
spec = eval(sys.argv[1])
G = bisim_quotient(runner.build(spec))[0]
reg = InfoRegistry(BitFilter(G))
full = explore(reg, 3000)
print(spec, 'explored<=3000 full:', full, len(reg.sets))
allc = list(range(len(reg.sets)))
adj = incompatible_pairs(reg, allc, set(allc))
for use_adj in (False, True):
    t = time.time()
    W = cover_greedy(reg, reg.bf.A, deadline=time.perf_counter()+20, restarts=4, cap=600, adj=adj if use_adj else None)
    if W is None: print(' adj', use_adj, 'none', round(time.time()-t,1)); continue
    cex = verify_antichain_reg(reg, *W, deadline=time.perf_counter()+60)[0]
    print(' adj', use_adj, 'states', len(W[0]), 'valid', not cex, round(time.time()-t,1), 'disc', len(reg.sets), flush=True)
