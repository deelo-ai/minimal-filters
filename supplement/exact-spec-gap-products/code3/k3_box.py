"""k=3 test of Conjecture M on an INFORMATIVE unary sample (chi_f(Dist)=2 < sep=3), via the 'box' sub-sample of free D_3:
labelled words w #_i where every component of w has length <= L (exactly the words used in the proofs of Theorem P).
sep(box) <= sep(D_3 A) <= 27, so UNSAT at 26 states proves sep(D_3 A) = 27.
usage: k3_box.py nstates"""
import sys, itertools, time
sys.path.insert(0, '../code')
from sep import min_sep, sat_sep, apta, distinguishable_pairs, greedy_clique, interleavings
A = {(0,): True, (0, 0, 0): False}; k = 3; L = 3
s = min_sep(A); print('sep(A)', s, flush=True)
def letters(j, n): return tuple([j] * n)
P = {}
for i in range(k):
    for x, b in A.items():
        others = [j for j in range(k) if j != i]
        for a1 in range(L + 1):
            for a2 in range(L + 1):
                comps = {i: letters(i, len(x)), others[0]: letters(others[0], a1), others[1]: letters(others[1], a2)}
                for w1 in interleavings(comps[0], comps[1]):
                    for w in interleavings(w1, comps[2]):
                        P[tuple(w) + (k + i,)] = b
order, ch, lab = apta(P); cl = greedy_clique(order, ch, lab, distinguishable_pairs(order, ch, lab))
print('|P|', len(P), 'nodes', len(order), 'clique', len(cl), flush=True)
n = int(sys.argv[1]); t = time.time()
ok, _ = sat_sep(P, n, alphabet=list(range(2 * k)), clique=cl)
print('states', n, 'SAT' if ok else 'UNSAT', '%.1fs' % (time.time() - t), flush=True)
