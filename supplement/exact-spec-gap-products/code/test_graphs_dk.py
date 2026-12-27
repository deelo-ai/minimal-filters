"""Theorem G evidence: for small graphs G, sep(D_2(A_G)) vs chi_f(G)^2, chi(G * G), (chi(G)+3)^2, sep(A_G)^2.
usage: test_graphs_dk.py variant graphname   (variant perfect|free)"""
import sys, time, itertools
from sep import *
from graph_inst import gsample, cycle
from conormal import conormal_power, colourable
G = {'K2': (2, [(0, 1)]), 'P3': (3, [(0, 1), (1, 2)]), 'K3': (3, [(0, 1), (1, 2), (0, 2)]),
     'C4': (4, cycle(4)), 'C5': (5, cycle(5)), 'K4': (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
     'P4': (4, [(0, 1), (1, 2), (2, 3)]), 'S3': (4, [(0, 1), (0, 2), (0, 3)])}
variant, name = sys.argv[1], sys.argv[2]
n, E = G[name]
A = gsample(n, E); sig = n + len(E)
t0 = time.time()
sA = min_sep(A)
V1 = list(range(n)); chif = chi_frac(V1, E); chiG = chi_sat(V1, E)
V2, E2 = conormal_power(n, E, 2)
c2 = next(c for c in range(1, 40) if colourable(V2, E2, c))
P = disj_product(A, 2, sigma=sig) if variant == 'perfect' else disj_product_free(A, 2, sigma=sig)
s2, dfa = min_sep(P, lo=c2, return_dfa=True)   # lo justified by Theorem P(b): sep(D_2) >= chi(Dist^{*2}) >= chi(G*G)
assert check_dfa(P, dfa)
ok = chif ** 2 - 1e-9 <= c2 <= s2 <= max(2, sA ** 2) and sA <= chiG + 3
print(name, variant, 'chi_f(G)=%.3f chi(G)=%d sep(A_G)=%d chi(G*G)=%d sep(D_2 A_G)=%d sep(A_G)^2=%d |D_2|=%d bounds_ok=%s %.1fs'
      % (chif, chiG, sA, c2, s2, sA ** 2, len(P), ok, time.time() - t0), flush=True)
