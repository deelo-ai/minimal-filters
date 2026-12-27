import sys, random, time
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import runner
from sso_sat import sso_sat_min
for inst in ([32,40,0],[32,40,1],[32,20,2],[32,10,0],[32,20,0]):
    F = runner.build(["sso", inst])
    t=time.perf_counter(); r = sso_sat_min(F, deadline=t+3)
    print(inst, "clique_lb", r["clique_lb"], "lb", r["lb"], "min", r["min"], round(time.perf_counter()-t,2), flush=True)
