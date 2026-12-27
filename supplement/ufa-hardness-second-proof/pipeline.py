"""Lemma 7.1 (F^2), spine probing F^P, Bin (con:bin of pfdm.tex) and spine-restricted Bin' -- own code."""
from filt import mk, add_v, add_e

def colour_compress(F, P=None):
    """F^2 if P is None, else F^P (probes only from v in P)."""
    G = mk(); cols = sorted(set(F['col'].values()), key=repr)
    for v in F['col']: add_v(G, ('o', v), 0)
    add_v(G, 'ONE', 1); add_v(G, 'ZERO', 0)
    for v, d in F['tr'].items():
        for y, ws in d.items():
            for w in ws: add_e(G, ('o', v), y, ('o', w))
    for v in F['col']:
        if P is not None and v not in P: continue
        for c in cols: add_e(G, ('o', v), ('!', c), 'ONE' if F['col'][v] == c else 'ZERO')
    G['V0'] = [('o', v) for v in F['V0']]
    Pn = None if P is None else {('o', v) for v in P} | {'ONE', 'ZERO'}
    return G, Pn

def binarise(G, spine=None, g0=0, g1=1):
    Ys = sorted(G['Y'], key=repr); m = len(Ys) + 1
    B = mk()
    for v in G['col']:
        for io in (0, 1):
            for j in range(m): add_v(B, (v, io, j), G['col'][v] if j == 0 else g0)
    add_v(B, 'X', g1); add_v(B, "X'", g1)
    for v in G['col']:
        for io in (0, 1):
            for j in range(m-1): add_e(B, (v, io, j), 'a', (v, io, j+1))
            if spine is None or v in spine: add_e(B, (v, io, m-1), 'a', 'X')
            for j in range(m-1):
                for w in G['tr'].get(v, {}).get(Ys[j], ()): add_e(B, (v, io, j), 'b', (w, 0, 0))
        add_e(B, (v, 0, m-1), 'b', (v, 1, 0))
    add_e(B, 'X', 'a', "X'")
    B['V0'] = [(v, 0, 0) for v in G['V0']]
    PB = None if spine is None else {(v, io, j) for v in spine for io in (0, 1) for j in range(m)} | {'X', "X'"}
    return B, PB, m
