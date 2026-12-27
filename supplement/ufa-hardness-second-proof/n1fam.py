"""The family F(T) of sso-upper Theorem N1, re-implemented from the text (explicit pattern list), plus an
exact slot-SAT for the hitting number (all 2^m points allowed; no domination argument)."""
import itertools, math, sys, random
from pysat.solvers import Cadical153

def g(x, n): return format(x ^ (x >> 1), '0%db' % n) if n > 0 else ''

GAMMA = ['0**', '1**', '*0*', '*1*', '**0', '**1', '*01']
TL = {0: '11*', 1: '1*1'}

def family(d, Rh, Rv, t0, n):
    b = 1
    while b < max(1, math.ceil(math.log2(d)) if d > 1 else 1): b *= 2
    beta = int(math.log2(b))
    code = lambda t: format(t, '0%db' % b)
    blocks = [(pi, pj, k) for pi in (0, 1) for pj in (0, 1) for k in range(b)]
    bidx = {B: i for i, B in enumerate(blocks)}
    m = 2*n + beta + 12*b
    kstr = lambda k: format(k, '0%db' % beta) if beta > 0 else ''
    def addr(x, y, k): return g(x, n) + g(y, n) + kstr(k)
    def act(x, y, k): return bidx[(x % 2, y % 2, k)]
    def mk(addrpart, blk, default):
        data = [default] * len(blocks)
        for i, s in blk.items():
            assert data[i] == default or data[i] == s
            data[i] = s
        return addrpart + ''.join(data)
    fam = set()
    N = 2**n
    for x in range(N):
        for y in range(N):
            for k in range(b):
                for gm in GAMMA: fam.add(mk(addr(x, y, k), {act(x, y, k): gm}, '111'))
    for k in range(b):
        fam.add(mk(addr(0, 0, k), {act(0, 0, k): TL[int(code(t0)[k])]}, '***'))
    for x in range(N):
        for y in range(N):
            for t in range(d, 2**b):
                fam.add(mk(g(x, n) + g(y, n) + '*'*beta, {act(x, y, k): TL[1 - int(code(t)[k])] for k in range(b)}, '***'))
    def sub(u, v): return ''.join(a if a == c else '*' for a, c in zip(u, v))
    for x in range(N - 1):
        for y in range(N):
            for t in range(d):
                for u in range(d):
                    if (t, u) in Rh: continue
                    blk = {act(x, y, k): TL[1 - int(code(t)[k])] for k in range(b)}
                    blk.update({act(x+1, y, k): TL[1 - int(code(u)[k])] for k in range(b)})
                    fam.add(mk(sub(g(x, n), g(x+1, n)) + g(y, n) + '*'*beta, blk, '***'))
    for x in range(N):
        for y in range(N - 1):
            for t in range(d):
                for u in range(d):
                    if (t, u) in Rv: continue
                    blk = {act(x, y, k): TL[1 - int(code(t)[k])] for k in range(b)}
                    blk.update({act(x, y+1, k): TL[1 - int(code(u)[k])] for k in range(b)})
                    fam.add(mk(g(x, n) + sub(g(y, n), g(y+1, n)) + '*'*beta, blk, '***'))
    K = 2 * 4**n * b
    return sorted(fam), m, K

def disjoint(p, q): return any(a != b and a != '*' and b != '*' for a, b in zip(p, q))

def disjoint_clique(fam):
    """Greedy clique of pairwise disjoint patterns (each needs its own point)."""
    cl = []
    for p in sorted(fam, key=lambda p: -sum(c != '*' for c in p)):
        if all(disjoint(p, q) for q in cl): cl.append(p)
    return cl

def hit_le(fam, m, K, pin=None):
    """Exists a set of <= K points hitting every pattern? K slots of m bits each.
    pin: list of pairwise disjoint patterns; slot i is forced to hit pin[i] (sound w.l.o.g.)."""
    if pin is not None and len(pin) > K: return False
    top = [0]
    def nv(): top[0] += 1; return top[0]
    bit = [[nv() for i in range(m)] for s in range(K)]
    cls = []
    for p in fam:
        sel = []
        for s in range(K):
            h = nv(); sel.append(h)
            for i, c in enumerate(p):
                if c == '0': cls.append([-h, -bit[s][i]])
                elif c == '1': cls.append([-h, bit[s][i]])
        cls.append(sel)
    if pin is not None:
        for s, p in enumerate(pin):
            for i, c in enumerate(p):
                if c == '0': cls.append([-bit[s][i]])
                elif c == '1': cls.append([bit[s][i]])
    S = Cadical153(bootstrap_with=cls); r = S.solve(); S.delete(); return r
