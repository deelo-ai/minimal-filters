"""python3 test_apta.py l T N seed0 : exact minimum via prefix-tree DFA identification with
first-occurrence symmetry breaking only (no fooling set used). Checks min(F)=k on YES and
min(F)>=k+1 on NO, plus min(F)>=k (UNSAT at k-1) on every instance."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sso_red import build, brute_hct
from test_red import rand_inst
from apta_sat import min_sat
l, T, N, s0 = map(int, sys.argv[1:5])
cnt = {}
for seed in range(s0, s0 + N):
    nR = 1 + seed % 2
    A, Forb, Bad = rand_inst(l, T, nR, [0.15, 0.3, 0.45][seed % 3], 0.2, seed)
    F, k, _ = build(l, T, A, Forb, Bad)
    ex = brute_hct(l, T, A, Forb, Bad)[0]
    t0 = time.time(); rk, n = min_sat(F, k); t1 = time.time()
    rk1, _ = min_sat(F, k - 1); t2 = time.time()
    out = ['seed', seed, 'l', l, 'T', T, 'nodes', n, 'k', k, 'HCT', ex, 'SAT@k', rk, round(t1-t0,1), 'SAT@k-1', rk1, round(t2-t1,1)]
    if not ex:
        rk2, _ = min_sat(F, k + 1); out += ['SAT@k+1', rk2]
    ok = (rk == ex) and (rk1 is False)
    cnt[(ex, ok)] = cnt.get((ex, ok), 0) + 1
    print(*out, 'OK' if ok else 'FAIL', flush=True)
print('counts', cnt)
