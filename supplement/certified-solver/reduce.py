"""Semantics-preserving pre-reduction of a filter (proof.md, Lemma 5):
quotient by the coarsest colour-respecting bisimulation.

Blocks start as 'same colour set'; refined by the signature
(block, for each observation the SET of successor blocks) until stable."""
import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))
from filters import Filter


def bisim_quotient(F):
    vs = sorted(F.V, key=repr)
    Ys = sorted(F.Y, key=repr)
    succ = {v: [sorted(F.succ(v, y), key=repr) for y in Ys] for v in vs}
    ids = {}
    block = {v: ids.setdefault(frozenset(F.c[v]), len(ids)) for v in vs}
    nb = len(ids)
    while True:
        sig = {}
        new = {}
        for v in vs:
            key = (block[v],) + tuple(frozenset(block[w] for w in ts) for ts in succ[v])
            new[v] = sig.setdefault(key, len(sig))
        if len(sig) == nb:
            break
        block, nb = new, len(sig)
    tr = set()
    for v in vs:
        for a, ts in enumerate(succ[v]):
            for w in ts:
                tr.add((block[v], Ys[a], block[w]))
    col = {block[v]: F.c[v] for v in vs}
    V0 = {block[v] for v in F.V0}
    return Filter.from_transitions(sorted(tr), V0, col, states=set(col), observations=F.Y,
                                   colour_set=F.C), block
