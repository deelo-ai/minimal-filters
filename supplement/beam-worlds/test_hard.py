"""the paper's hard filter F(N,l) and its planar beam worlds: SAT at k, UNSAT at k-1 (YES),
UNSAT at k (NO).  usage: python3 test_hard.py INSTANCE MODE  (MODE in F, dir, undir)"""
import sys, time
from itertools import product
from filt import determinize, sim_exists, greedy_clique, sim_exists_fixed
from world import h_block
from hard import trie_nfa, filter_F, dup_sinks
from world import planar_world
inst, mode = sys.argv[1], sys.argv[2]
if inst == 'l1edge':
    l, E = 1, {('0', '1'), ('1', '0')}
elif inst == 'l2K4':
    l = 2; A = [''.join(p) for p in product('01', repeat=2)]; E = {(u, v) for u in A for v in A if u != v}
elif inst == 'l2C4':
    l = 2; cyc = ['00', '01', '11', '10']; E = set()
    for i in range(4):
        E |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
F, k = filter_F(trie_nfa(l, E), l)
F = dup_sinks(F)
t0 = time.time()
if mode == 'F':
    W = F; info = ''
else:
    W, meta = planar_world(F, mode)
    info = 'T=%d crossings=%d |V_W|=%d' % (meta['T'], len(meta['drawing']['crossings']), len(W.V))
det = determinize(W)
print(inst, mode, '|V_F|=%d k=%d' % (len(F.V), k), info, '|Det|=%d' % len(det['states']), flush=True)
bitstr = lambda n: [''.join(p) for m in range(n + 1) for p in product('01', repeat=m)]
K = [list(p) for p in bitstr(l)] + [['n%d' % c] + list(q) for c in (1, 2, 3) for q in bitstr(l - 1)] \
    + [['0', 's1'], ['1', 's1'], ['n1', '!'], ['n2', '!'], ['n3', '!']]
def reach(w):
    S = W.V0
    for y in w:
        for z in ([y] if mode == 'F' else h_block(y, meta['T'], mode)):
            S = W.post(S, z)
    return S
cand = [reach(w) for w in K]
clique = greedy_clique(det, cand)
print('  fooling clique verified inside this filter: size %d (paper: %d)' % (len(clique), k), flush=True)
for kk in (k - 1, k):
    r = sim_exists_fixed(W, kk, det, clique)
    print('  simulator with %d states exists: %s   (%.1fs)' % (kk, r, time.time() - t0), flush=True)
