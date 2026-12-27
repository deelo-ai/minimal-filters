"""Theorem 1 with fewer labels (deepening pass).
mode 'dir2': directional beams, labels {s0,s1}; the data alphabet Y of F must have size <=2
             and is identified with the clock letters (y_A = s0, y_B = s1).
mode 'und3': undirected beams, labels {c0,c1,c2}; data letters Y -> {c1,c2};
             clock pattern lambda(t mod 4) = c0,c1,c0,c2 ; L(2)=L(T+1)=c0.
Own implementation of the drawing, clock, beams (B1)-(B5).  Returns an F2 world filter."""
import random
from collections import defaultdict
from core2 import F2

def merge_start(V, V0, E, col):
    iota = ('iota',)
    E2 = set(E)
    for v0 in V0:
        for (u, z, w) in E:
            if u == v0: E2.add((iota, z, w))
    col2 = dict(col); col2[iota] = frozenset().union(*(col[v] for v in V0))
    return [iota] + list(V), iota, E2, col2

def drawing(V, E, rnd):
    edges = sorted(E, key=repr)
    order = list(V); rnd.shuffle(order)
    # ports: random distinct x positions grouped by vertex box
    ends = defaultdict(list)
    for k, (u, z, w) in enumerate(edges):
        ends[u].append((k, 'tail')); ends[w].append((k, 'head'))
    port = {}; x = 0
    for v in order:
        L = ends[v][:]; rnd.shuffle(L)
        for it in L:
            x += 1; port[it] = x
        x += 1
    hs = list(range(1, len(edges) + 1)); rnd.shuffle(hs)
    h = {k: hs[k] for k in range(len(edges))}
    along = defaultdict(list)
    ncross = 0
    for a in range(len(edges)):
        for end in ('tail', 'head'):
            xa = port[(a, end)]
            for b in range(len(edges)):
                if b == a or h[b] >= h[a]: continue
                lo, hi = sorted((port[(b, 'tail')], port[(b, 'head')]))
                if lo < xa < hi:
                    X = ('X', a, end, b); ncross += 1
                    La = abs(port[(a, 'head')] - port[(a, 'tail')])
                    pa = h[b] if end == 'tail' else h[a] + La + (h[a] - h[b])
                    pb = h[b] + abs(xa - port[(b, 'tail')])
                    along[a].append((pa, X, 'V')); along[b].append((pb, X, 'H'))
    for k in along: along[k].sort(key=lambda t: t[0])
    return edges, along, ncross

def build(V, V0, E, col, mode, seed=0, single=False):
    rnd = random.Random(seed)
    V, iota, E, col = merge_start(V, V0, E, col)
    # reachable part only
    reach = {iota}; st = [iota]
    while st:
        u = st.pop()
        for (a, z, b) in E:
            if a == u and b not in reach: reach.add(b); st.append(b)
    V = [v for v in V if v in reach]; E = {e for e in E if e[0] in reach}
    Yin = sorted({z for (_, z, _) in E}, key=repr)
    if mode == 'dir4':     # Theorem 1 as before: Y disjoint from 2 clock letters
        clk = ['s0', 's1']; Ymap = {y: ('y', y) for y in Yin}
        mod, res = 2, {'V': 0, 'H': 1}
        Lc = lambda t: clk[t % 2]
    elif mode == 'und5':   # NEW: Y disjoint from 3 clock letters, pattern c0 c1 c0 c2
        clk = ['c0', 'c1', 'c2']; Ymap = {y: ('y', y) for y in Yin}
        mod, res = 4, {'V': 0, 'H': 2}
        pat = ['c0', 'c1', 'c0', 'c2']
        Lc = lambda t: pat[t % 4]
    elif mode == 'und5bad':   # ablation: 3 clock letters with period-3 pattern (violates the junction condition)
        clk = ['c0', 'c1', 'c2']; Ymap = {y: ('y', y) for y in Yin}
        mod, res = 3, {'V': 0, 'H': 1}
        Lc = lambda t: clk[t % 3]
    elif mode == 'dir2':
        assert len(Yin) <= 2
        clk = ['s0', 's1']; Ymap = {y: clk[i] for i, y in enumerate(Yin)}
        mod, res = 2, {'V': 0, 'H': 1}
        Lc = lambda t: clk[t % 2]
    else:
        assert len(Yin) <= 2
        clk = ['c0', 'c1', 'c2']; Ymap = {y: ['c1', 'c2'][i] for i, y in enumerate(Yin)}
        mod, res = 4, {'V': 0, 'H': 2}
        pat = ['c0', 'c1', 'c0', 'c2']
        Lc = lambda t: pat[t % 4]
    Y = sorted(Ymap.values())
    E = {(u, Ymap[z], v) for (u, z, v) in E}
    edges, along, ncross = drawing(V, E, rnd)
    times = {}; last = 1
    for k in range(len(edges)):
        t = 1
        for (_, X, role) in along.get(k, []):
            t += 1
            while t % mod != res[role]: t += 1
            times[(k, t)] = X
            last = max(last, t)
    T = last + 1
    if mode == 'und3' and (T + 1) % 2 == 1: T += 1
    lab = clk + [y for y in sorted(set(Ymap.values()), key=repr) if y not in clk]
    directional = mode in ('dir2', 'dir4')
    if mode == 'und3': assert Lc(T + 1) == 'c0' and Lc(2) == 'c0'
    C = frozenset().union(*col.values())
    Cs = sorted(C, key=repr)
    gam = [frozenset([g]) for g in Cs] if single else [C]
    wild = frozenset([Cs[0]]) if single else C
    colW = {v: col[v] for v in V}
    beams = set()
    def P(k, t):
        if t == 0: return edges[k][0]
        if t == T + 1: return edges[k][2]
        return times.get((k, t), ('p', k, t))
    for k, (u, y, v) in enumerate(edges):
        for t in range(1, T + 2):
            a, b = P(k, t - 1), P(k, t)
            beams.add((a, y if t == 1 else Lc(t), b))
            if b not in colW: colW[b] = wild
    if directional:
        signed = [(z, 1) for z in lab] + [(z, -1) for z in lab]
    else:
        signed = list(lab)
    for u in V:
        for gi, g in enumerate(gam):
            for y in Y:
                K = ('K', u, y, gi); colW[K] = g
                for z in lab: beams.add((K, z, K))
                prev = u
                for t in range(1, T + 1):
                    q = ('q', u, y, t, gi); colW[q] = g
                    beams.add((prev, y if t == 1 else Lc(t), q)); prev = q
                    exp = Lc(t + 1)
                    for w in signed:
                        if directional:
                            if w == (exp, 1): continue
                            if w[1] == 1: beams.add((q, w[0], K))
                            else: beams.add((K, w[0], q))
                        else:
                            if w == exp: continue
                            beams.add((q, w, K))
            K0 = ('K0', u, gi); colW[K0] = g
            for z in lab: beams.add((K0, z, K0))
            if directional:
                for z in lab: beams.add((K0, z, u))      # u -> K0 reads z-bar
            else:
                for z in clk:
                    if z not in Y: beams.add((u, z, K0))
    Ew = set()
    for (a, z, b) in beams:
        if directional:
            Ew.add((a, (z, 1), b)); Ew.add((b, (z, -1), a))
        else:
            Ew.add((a, z, b)); Ew.add((b, z, a))
    W = F2({iota}, Ew, colW, signed)
    return W, {'T': T, 'cross': ncross, 'regions': len(colW), 'Ymap': Ymap, 'clk': Lc}
