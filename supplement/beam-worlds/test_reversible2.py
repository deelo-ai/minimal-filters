"""l=2: reversible (two-way, deterministic, unknown dock) version of F_U for a YES instance
(C4, bipartite: every proper 3-colouring puts two addresses in one class).  If min > 21,
the colouring-in-transitions mechanism of the reduction is destroyed by reversibility."""
import sys
from itertools import product
from filt import determinize, greedy_clique, sim_exists_fixed
from oneway import FU, split_f
from hard import trie_nfa, dup_sinks
from test_reversible import two_way
inst = sys.argv[1]
l = 2; A = [''.join(p) for p in product('01', repeat=2)]
if inst == 'C4':
    cyc = ['00', '01', '11', '10']; Ec = set()
    for i in range(4): Ec |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
else:
    Ec = set()
F = dup_sinks(split_f(FU(trie_nfa(l, Ec), l)))
R = two_way(F); det = determinize(R)
bitstr = lambda n: [''.join(p) for m in range(n + 1) for p in product('01', repeat=m)]
K = [list(p) for p in bitstr(l)] + [['n%d' % c] + list(q) for c in (1, 2, 3) for q in bitstr(l - 1)] \
    + [['0', 's1'], ['1', 's1'], ['n1', '!'], ['n2', '!'], ['n3', '!']]
def reach(w):
    S = R.V0
    for y in w: S = R.post(S, y)
    return S
# extra candidates: u# for all addresses u (pairwise incompatible in the two-way world?)
extra = [list(u) + ['#'] for u in A]
cl = greedy_clique(det, [reach(w) for w in K] + [reach(w) for w in extra])
print(inst, '|Det|=%d clique (paper fooling set + u#) = %d' % (len(det['states']), len(cl)), flush=True)
for k in range(max(21, len(cl)), 40):
    r = sim_exists_fixed(R, k, det, cl)
    print('  simulator with %d states: %s' % (k, r), flush=True)
    if r: break
