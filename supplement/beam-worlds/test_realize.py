"""build grid worlds for random filters and check that flood fill reproduces the world filter
usage: python3 test_realize.py SEED N"""
import random, sys
from world import planar_world
from realize import realize, compare
from test_universality import rand_filter
from hard import trie_nfa, filter_F, dup_sinks
rng = random.Random(int(sys.argv[1]))
jobs = []
for tr in range(int(sys.argv[2])):
    jobs.append(rand_filter(rng, rng.randint(2, 5), ['a', 'b'], [0, 1, 2], rng.choice([0.2, 0.3, 0.4])))
jobs.append(dup_sinks(filter_F(trie_nfa(1, {('0', '1'), ('1', '0')}), 1)[0]))
for i, F in enumerate(jobs):
    for mode in ('dir', 'undir'):
        W, meta = planar_world(F, mode)
        G = realize(W, meta)
        n, ncell, nb = compare(W, G)
        xs = [c[0] for c in G['cell']]; ys = [c[1] for c in G['cell']]
        print(i, mode, 'regions=%d (=|V_W|=%d) free cells=%d beams=%d bbox=%dx%d  OK'
              % (n, len(W.V), ncell, nb, max(xs) - min(xs) + 1, max(ys) - min(ys) + 1), flush=True)
