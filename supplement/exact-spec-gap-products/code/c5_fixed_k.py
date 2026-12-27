"""Decide sep(D_2(A5)) <= kk for one kk.  usage: c5_fixed_k.py variant kk"""
import sys, time
from sep import *
from graph_inst import gsample, cycle
variant, kk = sys.argv[1], int(sys.argv[2])
A = gsample(5, cycle(5))
P = disj_product(A, 2, sigma=10) if variant == 'perfect' else disj_product_free(A, 2, sigma=10)
o, c, l = apta(P); d = distinguishable_pairs(o, c, l); cl = greedy_clique(o, c, l, d)
t = time.time()
ok, dfa = sat_sep(P, kk, clique=cl, want_model=True, conflict_depth=2, solver=(sys.argv[3] if len(sys.argv) > 3 else 'cadical'))
if ok: assert check_dfa(P, dfa)
print(variant, 'states', kk, 'SAT' if ok else 'UNSAT', '%.1fs' % (time.time() - t), flush=True)
