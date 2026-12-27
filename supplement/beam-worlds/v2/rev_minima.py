"""Exact minima / bounds for the reversible (two-way) l=2 union-of-DFAs worlds (Section 8 data).
Uses the track's builders (oneway.FU, hard.trie_nfa) and the clique-fixed SAT of filt.py."""
import sys, time, random
sys.path.insert(0, '..')
from itertools import product
from filt import determinize, incompatible, add_letters, TOP, sim_exists_fixed
from oneway import FU, split_f
from hard import trie_nfa, dup_sinks
from test_reversible import two_way
inst, k0, k1_ = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
A = [''.join(p) for p in product('01', repeat=2)]
Ec = set()
if inst == 'C4':
    cyc = ['00', '01', '11', '10']
    for i in range(4): Ec |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
if inst == 'K4':
    Ec = {(a, b) for a in A for b in A if a != b}
R = two_way(dup_sinks(split_f(FU(trie_nfa(2, Ec), 2))))
det = determinize(R); add_letters(det); S = [x for x in det['states'] if x != TOP]
inc = {}
def I(a, b):
    k = (a, b) if id(a) < id(b) else (b, a)
    if k not in inc: inc[k] = incompatible(det, a, b)
    return inc[k]
best = []; rng = random.Random(1)
for rep in range(30):
    rng.shuffle(S); cl = [det['init']]
    for x in S:
        if x != det['init'] and all(I(x, y) for y in cl): cl.append(x)
    if len(cl) > len(best): best = cl[:]
print(inst, '|Det| =', len(S), 'fooling clique =', len(best), flush=True)
for k in range(max(k0, len(best)), k1_ + 1):
    t = time.time(); r = sim_exists_fixed(R, k, det, best)
    print('  k=%d simulator exists: %s  (%.0fs)' % (k, r, time.time() - t), flush=True)
    if r: break
