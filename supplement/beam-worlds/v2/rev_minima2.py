"""independent re-computation (core2 solver) of the reversible l=2 minima"""
import sys, time
sys.path.insert(0, '..')
from itertools import product
from oneway import FU, split_f
from hard import trie_nfa, dup_sinks
from test_reversible import two_way
from core2 import F2, info_states, greedy_clique, sim_ok_fixed
inst, k0, k1_ = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
A = [''.join(p) for p in product('01', repeat=2)]
Ec = set()
if inst == 'C4':
    cyc = ['00', '01', '11', '10']
    for i in range(4): Ec |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
if inst == 'K4':
    Ec = {(a, b) for a in A for b in A if a != b}
R = two_way(dup_sinks(split_f(FU(trie_nfa(2, Ec), 2))))
for u in R.V:
    for z, vs in R.succ[u].items(): assert len(vs) <= 1
F = F2(R.V0, R.E, R.col, R.Z)
det = info_states(F, collapse=False)
cl = greedy_clique(F, det, reps=60)
print(inst, 'info states', len(det[0]), 'clique', len(cl), flush=True)
for k in range(max(k0, len(cl)), k1_ + 1):
    t = time.time(); r = sim_ok_fixed(F, k, det, cl)
    print('  k=%d: %s (%.0fs)' % (k, r, time.time() - t), flush=True)
    if r: break
