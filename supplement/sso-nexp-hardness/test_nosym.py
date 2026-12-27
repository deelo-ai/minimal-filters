# no symmetry breaking: check min(F)=k exactly on tiny instances (SAT at k, UNSAT at k-1) or UNSAT at k for NO
import sys, time
from test_red import rand_inst
from sso_red import *
from sat_sim import simulate_sat
for seed in range(int(sys.argv[1]), int(sys.argv[2])):
    l, T = 1, int(sys.argv[3])
    A, Forb, Bad = rand_inst(l, T, 1, 0.4, 0.3, seed)
    F, k, sinks = build(l, T, A, Forb, Bad)
    ex, _ = brute_hct(l, T, A, Forb, Bad)
    t = time.time()
    r1, _ = simulate_sat(F, k, None)
    r0, _ = simulate_sat(F, k - 1, None)
    print('nosym seed', seed, 'T', T, 'k', k, 'hct', ex, 'sat@k', r1, 'sat@k-1', r0, round(time.time() - t, 1), flush=True)
    assert r1 == ex and r0 is False
