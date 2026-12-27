"""python3 test_apta_G.py l T N seed0 : the 2-colour spine-probe filter G=F^P (whose spine NFA gives
the two disjoint UFAs A0,A1). Exact minimum by prefix-tree SAT, no fooling set:
expect SAT at k+1 iff HCT solvable, and UNSAT at k always."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sso_red import build, brute_hct, is_sso
from test_red import rand_inst
from apta_sat import min_sat
from unamb import spine_of_F, probe_spine, unambiguous, spine_exact
l, T, N, s0 = map(int, sys.argv[1:5])
cnt = {}
for seed in range(s0, s0 + N):
    nR = 1 + seed % 2
    A, Forb, Bad = rand_inst(l, T, nR, [0.15, 0.3, 0.45][seed % 3], 0.2, seed)
    F, k, _ = build(l, T, A, Forb, Bad)
    P = spine_of_F(F)
    G, PG = probe_spine(F, P)
    assert is_sso(G)[0] and spine_exact(G, PG)[0] and unambiguous(G, PG)
    ex = brute_hct(l, T, A, Forb, Bad)[0]
    t0 = time.time(); r1, n = min_sat(G, k + 1); t1 = time.time(); r0, _ = min_sat(G, k); t2 = time.time()
    ok = (r1 == ex) and (r0 is False)
    cnt[(ex, ok)] = cnt.get((ex, ok), 0) + 1
    print('seed', seed, 'l', l, 'T', T, 'nodes', n, 'k+1', k + 1, 'HCT', ex, 'SAT@k+1', r1, round(t1-t0,1), 'SAT@k', r0, round(t2-t1,1), 'OK' if ok else 'FAIL', flush=True)
print('counts', cnt)
