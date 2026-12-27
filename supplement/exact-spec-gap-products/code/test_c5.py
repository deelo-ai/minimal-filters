"""C5 graph sample A5 under the disjunctive power.  usage: test_c5.py variant k"""
import sys, time
from sep import *
from graph_inst import gsample, cycle
variant, k = sys.argv[1], int(sys.argv[2])
A = gsample(5, cycle(5))
t0 = time.time()
s = min_sep(A)
order, V, E = dist_graph(A)
print('sep(A5)=', s, 'chi(Dist)=', chi_sat(V, E), 'chi_f(Dist)=%.4f' % chi_frac(V, E), flush=True)
P = disj_product(A, k, sigma=10) if variant == 'perfect' else disj_product_free(A, k, sigma=10)
print('|D_k|', len(P), flush=True)
lo = int(sys.argv[3]) if len(sys.argv) > 3 else 1
sk, dfa = min_sep(P, lo=lo, verbose=True, return_dfa=True)
print("NOTE: search started at lo =", lo, "(justified by Theorem P lower bound chi(Dist^{*k}))")
assert check_dfa(P, dfa)
print('variant', variant, 'k', k, 'sep(D_k A5)=', sk, 'sep(A5)^k=', s ** k, '%.1fs' % (time.time() - t0))
