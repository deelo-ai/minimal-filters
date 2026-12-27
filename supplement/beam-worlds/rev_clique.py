"""lower bounds (fooling cliques over all information states) for the reversible l=2 worlds"""
import sys, random
from itertools import product
from filt import determinize, incompatible, add_letters, TOP
from oneway import FU, split_f
from hard import trie_nfa, dup_sinks
from test_reversible import two_way
for inst in ['C4', 'empty', 'K4']:
    A = [''.join(p) for p in product('01', repeat=2)]
    Ec = set()
    if inst == 'C4':
        cyc = ['00', '01', '11', '10']
        for i in range(4): Ec |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
    if inst == 'K4':
        Ec = {(a, b) for a in A for b in A if a != b}
    R = two_way(dup_sinks(split_f(FU(trie_nfa(2, Ec), 2))))
    det = determinize(R); add_letters(det); S = [x for x in det["states"] if x != TOP]
    inc = {}
    def I(a, b):
        k = (a, b) if id(a) < id(b) else (b, a)
        if k not in inc: inc[k] = incompatible(det, a, b)
        return inc[k]
    best = 0; rng = random.Random(1)
    for rep in range(int(sys.argv[1])):
        rng.shuffle(S); cl = []
        for x in S:
            if all(I(x, y) for y in cl): cl.append(x)
        best = max(best, len(cl))
    print(inst, '|Det|=%d best greedy fooling clique = %d' % (len(S), best), flush=True)
