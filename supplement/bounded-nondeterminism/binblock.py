"""Bin_sep applied to the block tiling filter: structure check (union of 6beta+6 DFAs over {a,b},
width <= 6beta+6, D(Bin) <= (2|Y|+4) D(F), size n(Bin) >= n(F)).  usage: python3 binblock.py"""
import random, math
from blockfilter import Inst, to_filter
from bincheck import bin_sep

def bfs(V0, delta):
    start = frozenset(V0); seen = {start}; st = [start]
    while st:
        X = st.pop(); succ = {}
        for v in X:
            for y, ws in delta[v].items():
                succ.setdefault(y, set()).update(ws)
        for y, W in succ.items():
            W = frozenset(W)
            if W not in seen: seen.add(W); st.append(W)
    return seen

def size(V0, delta, col, nY, k):
    return len(col) + nY + 5 + sum(len(ws) for dv in delta.values() for ws in dv.values()) + math.ceil(math.log2(k + 1))

random.seed(5)
for (b, beta, nt) in [(1, 1, 2), (2, 1, 2), (1, 2, 2), (3, 1, 2)]:
    T = list(range(nt))
    Rh = {(a, c) for a in T for c in T if random.random() < .6}
    Rv = {(a, c) for a in T for c in T if random.random() < .6}
    inst = Inst(b, beta, T, 0, Rh, Rv)
    comps = inst.components(); Y = inst.Y()
    V0, dl, col = to_filter(comps); SF = bfs(V0, dl)
    B = bin_sep(comps, Y, 'BAD', 'TILE')
    # each component deterministic with one initial vertex: by construction dict-valued delta
    V0b, dlb, colb = to_filter(B); SB = bfs(V0b, dlb)
    wF = max(len(X) for X in SF); wB = max(len(X) for X in SB)
    k0 = inst.k0(); kB = (len(Y) + 1) * k0 + 1
    nF, nB = size(V0, dl, col, len(Y), k0), size(V0b, dlb, colb, 2, kB)
    print(f"b={b} beta={beta}: comps F={len(comps)} Bin={len(B)} (6beta+6={6*beta+6}); width F={wF} Bin={wB}; "
          f"D F={len(SF)} Bin={len(SB)} <= (2|Y|+4)D(F)={(2*len(Y)+4)*len(SF)}; n F={nF} Bin={nB}; k'={kB}", flush=True)
    assert len(B) == len(comps) and wB <= len(comps) and len(SB) <= (2*len(Y)+4)*len(SF) and nB >= nF
print("ok")
