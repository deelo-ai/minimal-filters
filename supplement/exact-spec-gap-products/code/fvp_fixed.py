"""Decide sep(free D_2(A)) <= kk for sample IDX of test_free_vs_perfect.py.  usage: fvp_fixed.py IDX kk"""
import sys, time
from sep import *
exec(open('test_free_vs_perfect.py').read().split('A = S[')[0].split('from sep import *')[1])
A = S[int(sys.argv[1])]; kk = int(sys.argv[2])
P = disj_product_free(A, 2, sigma=2)
o, c, l = apta(P); d = distinguishable_pairs(o, c, l); cl = greedy_clique(o, c, l, d)
t = time.time(); ok, dfa = sat_sep(P, kk, clique=cl, want_model=True)
if ok: assert check_dfa(P, dfa)
print('sample', sys.argv[1], 'free D2 states', kk, 'SAT' if ok else 'UNSAT', '%.1fs' % (time.time() - t), flush=True)
