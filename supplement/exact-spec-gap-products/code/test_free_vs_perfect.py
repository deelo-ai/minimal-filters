"""Same base samples (sub-multiplicative in the perfect variant) under the free variant.
usage: test_free_vs_perfect.py IDX"""
import sys, time
from sep import *
S = [{(1, 1, 0): True, (0, 0, 1): True, (0, 1, 0): False},
     {(1, 1, 1): True, (0, 1, 1): True, (1, 1, 0): True, (1, 0, 0): False, (1, 0, 1): False},
     {(1, 1, 1): True, (0, 1, 0): True, (0, 1, 1): True, (0, 0, 1): True, (1, 0, 0): False, (0, 0, 0): False},
     {(0, 1, 1): True, (1, 1, 0): True, (1, 1, 1): True, (1, 0, 1): True, (0, 0, 0): False, (0, 0, 1): False}]
A = S[int(sys.argv[1])]
t = time.time()
s = min_sep(A)
o, V, E = dist_graph(A)
cf = chi_frac(V, E)
Pp = disj_product(A, 2, sigma=2); sp, dp = min_sep(Pp, return_dfa=True); assert check_dfa(Pp, dp)
Pf = disj_product_free(A, 2, sigma=2)
lo = max(s, int(-(-(s * cf) // 1)))
sf, df = min_sep(Pf, lo=lo, return_dfa=True, verbose=True); assert check_dfa(Pf, df)
print('sample', sys.argv[1], 'sep(A)', s, 'chi_f(Dist)', cf, 'perfect sep(D2)', sp, 'free sep(D2)', sf, '(free search started at P(d) bound', lo, ') %.1fs' % (time.time() - t), flush=True)
