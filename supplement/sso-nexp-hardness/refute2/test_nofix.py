import random, sys, time
from core import *; from build import *; from test_main import rinst
seed = int(sys.argv[1]); l, T = int(sys.argv[2]), int(sys.argv[3])
rnd = random.Random(seed)
for trial in range(200):
    A, Forb, Bad = rinst(rnd, l, T, 2, 0.2, 0.3, 'rand')
    if hct_solve(l, T, A, Forb, Bad) is None: break
F, k = build(l, T, A, Forb, Bad)
t0 = time.time()
print('NO instance, k =', k, 'unassisted SAT at k:', sat_sim(F, k), round(time.time() - t0, 1), flush=True)
t0 = time.time()
print('unassisted SAT at k+1:', sat_sim(F, k + 1), round(time.time() - t0, 1), flush=True)
