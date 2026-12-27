"""Subset-construct the layered NFA of subcube_nexp.py and count DFA states (evidence that the
family is also DFA-presentable in polynomial size).  usage: python3 dfa_size.py"""
import random
from subcube_nexp import Inst, branches, rand_inst, family_semantic
def dfa_states(inst):
    br = branches(inst); m = inst.m
    layer = {frozenset((i, init) for i, (_, _, init) in enumerate(br))}; total = 1
    for pos in range(m):
        nxt = set()
        for S in layer:
            for sym in '01*':
                T = frozenset((i, j) for (i, info) in S for j in [br[i][1](pos, sym, info)] if j is not None)
                if T: nxt.add(T)
        total += len(nxt); layer = nxt
    return total
rng = random.Random(7)
for n in range(1, 7):
    for d in (2, 3, 4):
        pairs = [(t, u) for t in range(d) for u in range(d)]
        inst = Inst(d, [p for p in pairs if rng.random() < .5], [p for p in pairs if rng.random() < .5], 0, n)
        print(f'n={n} d={d} b={inst.b} m={inst.m} DFA states={dfa_states(inst)}', flush=True)
