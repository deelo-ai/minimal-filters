"""Re-run of test_graphs_dk free WITHOUT the lo=chi(G*G) start, so P(c) is actually tested.
usage: graphs_nolo.py name"""
import sys, time
sys.path.insert(0, '../code')
from sep import *
from graph_inst import gsample, cycle
from conormal import conormal_power, colourable
G = {'K2': (2, [(0, 1)]), 'P3': (3, [(0, 1), (1, 2)]), 'K3': (3, [(0, 1), (1, 2), (0, 2)]),
     'C4': (4, cycle(4)), 'P4': (4, [(0, 1), (1, 2), (2, 3)]), 'S3': (4, [(0, 1), (0, 2), (0, 3)])}
name = sys.argv[1]; n, E = G[name]
A = gsample(n, E); sig = n + len(E); t0 = time.time()
sA = min_sep(A, verbose=False); V1 = list(range(n)); chif = chi_frac(V1, E)
V2, E2 = conormal_power(n, E, 2); c2 = next(c for c in range(1, 40) if colourable(V2, E2, c))
P = disj_product_free(A, 2, sigma=sig)
s2, dfa = min_sep(P, lo=1, return_dfa=True, verbose=True); assert check_dfa(P, dfa)
print(name, 'free(lo=1) chi_f=%.2f sep(A)=%d chi(G*G)=%d sep(D2)=%d P(c)ok=%s P(b)ok=%s %.1fs' % (chif, sA, c2, s2, c2 <= s2, sA <= s2 <= max(2, sA*sA), time.time()-t0), flush=True)
