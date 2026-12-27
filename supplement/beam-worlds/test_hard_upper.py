"""upper bound for the hard instances without SAT on the world: take a k-state simulator D of
F (found by SAT on F), extend it by self-loops on every non-Y letter (proof of Thm 1), and
check exactly (product BFS) that it output simulates the planar world."""
import sys, time
from itertools import product
from filt import determinize, sim_model, check_simulates, add_letters
from hard import trie_nfa, filter_F, dup_sinks
from world import planar_world, merge_start
inst = sys.argv[1]
if inst == 'l1edge': l, E = 1, {('0', '1'), ('1', '0')}
else:
    l = 2; cyc = ['00', '01', '11', '10']; E = set()
    for i in range(4): E |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
F, k = filter_F(trie_nfa(l, E), l); F = dup_sinks(F)
D = sim_model(merge_start(F), k)
print(inst, 'k=%d simulator of F found: %s' % (k, D is not None), flush=True)
for mode in ('dir', 'undir'):
    W, meta = planar_world(F, mode); det = add_letters(determinize(W))
    print('  %s world |V_W|=%d |Det_W|=%d : self-loop extension of D simulates the world: %s'
          % (mode, len(W.V), len(det['states']), check_simulates(D, W, det)), flush=True)
