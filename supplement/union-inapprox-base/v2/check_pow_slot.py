"""Filter-level exact check for the cheap power (Lemma 5.1, k=2) of the slot presentation of a
small hypergraph: m(F[Q]) = alpha(Q) + tau(Q) beta(Q), with tau(Q) = chi of the product
hypergraph (Lemma 7.4(b)), computed by brute force."""
import sys, time
from boxlib import *
from check_slot import slot_box
name = sys.argv[1]; t = int(sys.argv[2])
H = {'P3': (2, [(0,1),(1,2)], 2, 1), 'K3+K1': (2, [(0,1),(1,2),(0,2)], 2, 2),
     'edge3': (2, [(0,1,2)], 3, 1)}[name]
P = slot_box(*H); Q = cheap_power(P, 2, t)
assert Q.table() == intended_power_table(P, 2, t)
T = Q.table(); tau0 = tau_brute(P.ell, P.L, P.table(), P.r); tau = tau_brute(Q.ell, Q.L, T, Q.r)
alpha = 2 ** (Q.ell + 1) + 1 + Q.r; beta = 2 ** Q.L - 1; pred = alpha + tau * beta
t0 = time.time(); sat, unsat, nD, ncl = min_filter_check(Q, pred)
print(f'{name} k=2 t={t}: tau(P)={tau0} tau(Q)={tau} predicted m={pred} SAT@m={sat} UNSAT@m-1={unsat} |Det|={nD} clique={ncl} ({time.time()-t0:.1f}s)')
assert sat and unsat; print('OK')
