"""How much do merge orders matter for the greedy quotient upper bound?"""
import sys, time, random
import os
sys.path[:0]=[os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'),os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../lib')]
import runner
from lazymin import *
import lazymin
spec = eval(sys.argv[1])
F = runner.build(spec)
reg = InfoRegistry(BitFilter(F)); print('full', explore(reg, 20000), len(reg.sets))
free = unconstrained(reg, (1 << reg.bf.NC) - 1)
W = moore_ub(reg, reg.bf.A, reg.bf.NC); print('moore', len(W[0]))
t = time.time(); W = greedy_quotient(reg, reg.bf.A, free, work_limit=3e7); print('greedy bfs', len(W[0]), round(time.time()-t, 1))
from cover_greedy import cover_greedy
for rs in (1, 3, 8):
    t = time.time(); W = cover_greedy(reg, reg.bf.A, deadline=time.perf_counter()+60, restarts=rs, free=free)
    if W is None: print('cover none'); continue
    cex, _ = verify_product(reg, *W)
    print('cover restarts', rs, len(W[0]), 'valid', not cex, round(time.time()-t, 1), flush=True)
allT = list(range(len(reg.sets)))
t=time.time(); adj = incompatible_pairs(reg, allT, set(allT)); print('adj', round(time.time()-t,1))
for rs in (1, 3, 8):
    t = time.time(); W = cover_greedy(reg, reg.bf.A, deadline=time.perf_counter()+60, restarts=rs, free=free, adj=adj)
    if W is None: print('cover+adj none'); continue
    cex, _ = verify_product(reg, *W)
    print('cover+adj restarts', rs, len(W[0]), 'valid', not cex, round(time.time()-t, 1), flush=True)
