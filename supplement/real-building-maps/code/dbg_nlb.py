import sys, time
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "."), os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver"), os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")]
import regions, sensing
from reduce import bisim_quotient
from lazymin import solve
g, _ = regions.load_ipa("NLB")
F = sensing.build_filter(g, "id", "room")
G, _ = bisim_quotient(F)
print(len(F.V), len(G.V), flush=True)
t = time.time()
r = solve(G, time_limit=60, verbose=True) if 'verbose' in solve.__code__.co_varnames else solve(G, time_limit=60)
print(r.lb, r.ub, r.optimal, time.time() - t)
