"""From an arbitrary filter to a planar beam world with the same minimum.

Pipeline (robot.md, Sections 3-5):
  merge_start   : one initial vertex (Lemma merge of the paper)
  drawing       : orthogonal drawing of the transition graph; list of crossings
  planar_world  : clocked edge paths through junction regions, shadows, closets
                  mode='dir'   directional beams, letters Y + {s0,s1} (+ reversed letters)
                  mode='undir' undirected beams,  letters Y + {c0,c1,c2,c3}
"""
from filt import Filter
from collections import defaultdict


def bar(z):
    return ('~', z)


def merge_start(F):
    """add a fresh initial vertex iota with c(iota)=C(F,eps) and iota -y-> v whenever
    v0 -y-> v for some v0 in V0."""
    iota = ('iota',)
    E = set(F.E)
    for v0 in F.V0:
        for z, vs in F.succ[v0].items():
            for v in vs:
                E.add((iota, z, v))
    col = dict(F.col); col[iota] = F.out(F.V0)
    return Filter([iota] + F.V, {iota}, F.Z, E, col, F.C).trim()


def vertex_order(F):
    """DFS preorder from the initial vertices (then the rest)."""
    seen = []; mark = set()
    def dfs(u):
        stack = [u]
        while stack:
            w = stack.pop()
            if w in mark:
                continue
            mark.add(w); seen.append(w)
            nxt = sorted({v for z in sorted(F.succ[w], key=repr) for v in F.succ[w][z]}, key=repr)
            for v in reversed(nxt):
                if v not in mark:
                    stack.append(v)
    for u in sorted(F.V0, key=repr):
        dfs(u)
    for u in F.V:
        if u not in mark:
            dfs(u)
    return seen


def drawing(F, order_vertices=None):
    """orthogonal drawing: vertices are boxes on the line y=0 (in DFS preorder), edge k
    leaves its tail upward at its own port, runs horizontally at its own height, and
    enters its head downward at its own port.  Ports inside a box: arcs to the left first
    (farthest outermost), then self-loops, then arcs to the right (farthest outermost);
    heights increase with the length of the port interval.  For a laminar family of arcs
    (e.g. a tree in preorder) there are no crossings.  Returns the crossings and, for
    every edge, its crossings in the order of traversal (tail -> head)."""
    edges = sorted(F.E, key=repr)
    Vord = order_vertices or vertex_order(F)
    pos = {v: i for i, v in enumerate(Vord)}
    ends = {v: [] for v in Vord}
    for k, (u, z, w) in enumerate(edges):
        ends[u].append((k, 'tail', w)); ends[w].append((k, 'head', u))
    ports = {}; boxes = {}; x = 0
    for v in Vord:
        lo = x
        def key(item):
            k, end, other = item
            d = pos[other] - pos[v]
            if d < 0:
                return (0, pos[other], k)          # farther left -> further left
            if d == 0:
                return (1, 0 if end == 'tail' else 1, k)
            return (2, pos[other], -k)             # farther right -> further right
        for (k, end, other) in sorted(ends[v], key=key):
            x += 1; ports[(k, end)] = x
        boxes[v] = (lo + 1, max(x, lo + 1))
        x += 1
    span = {k: abs(ports[(k, 'head')] - ports[(k, 'tail')]) for k in range(len(edges))}
    rank = sorted(range(len(edges)), key=lambda k: (span[k], k))
    h = {k: i + 1 for i, k in enumerate(rank)}
    crossings = []   # (vertical edge, end, horizontal edge, (x, y))
    for a in range(len(edges)):
        for end in ('tail', 'head'):
            xa = ports[(a, end)]
            for b in range(len(edges)):
                if b == a or h[b] >= h[a]:
                    continue
                lo, hi = sorted((ports[(b, 'tail')], ports[(b, 'head')]))
                if lo < xa < hi:
                    crossings.append((a, end, b, (xa, h[b])))
    order = defaultdict(list)
    for X in crossings:
        a, end, b, (xx, yy) = X
        # position along a: tail vertical going up (param yy), head vertical going down
        La = abs(ports[(a, 'head')] - ports[(a, 'tail')])
        if end == 'tail':
            pa = yy
        else:
            pa = h[a] + La + (h[a] - yy)
        order[a].append((pa, X, 'V'))
        # position along b: horizontal, from tail port to head port
        pb = h[b] + abs(xx - ports[(b, 'tail')])
        order[b].append((pb, X, 'H'))
    for k in order:
        order[k].sort(key=lambda t: t[0])
    return {'edges': edges, 'ports': ports, 'h': h, 'boxes': boxes, 'order_vertices': Vord,
            'crossings': crossings, 'order': order}


def clock(t, mode):
    if mode == 'dir':
        return ('s', t % 2)
    return ('c', t % 4)


def planar_world(F, mode='dir', path_colour='wild', shadows=True, closets=True, separate=True, single_output=False):
    F = merge_start(F)
    D = drawing(F)
    edges = D['edges']; order = D['order']
    # residues: directional -> vertical role even times, horizontal role odd times
    #           undirected  -> vertical role times = 0 mod 4, horizontal role = 2 mod 4
    if mode == 'dir':
        mod, res = 2, {'V': 0, 'H': 1}
    else:
        mod, res = 4, {'V': 0, 'H': 2}
    if not separate:
        res = {'V': 0, 'H': 0}
    times = {}   # (edge, crossing) -> time
    last = {}
    for k in range(len(edges)):
        t = 1
        for (p, X, role) in order.get(k, []):
            t += 1
            while t % mod != res[role]:
                t += 1
            times[(k, X)] = t
        last[k] = t
    T = max(list(last.values()) + [1]) + 1
    Y = list(F.Z)
    clocks = sorted({clock(t, mode) for t in range(2, 2 + mod)})
    base = Y + clocks
    L = lambda e, t: edges[e][1] if t == 1 else clock(t, mode)
    junction_at = {}
    for (k, X), t in times.items():
        junction_at[(k, t)] = ('J', X[0], X[1], X[2])

    def P(k, t):
        if t == T + 1:
            return edges[k][2]
        return junction_at.get((k, t), ('p', k, t))

    beams = set()   # (a, z, b): directional: oriented a->b ; undirected: unordered
    col = {}
    C = F.C
    for v in F.V:
        col[v] = F.col[v]
    for k, (u, y, v) in enumerate(edges):
        prev = u
        for t in range(1, T + 2):
            cur = P(k, t)
            beams.add((prev, L(k, t), cur))
            if cur not in col:
                col[cur] = C if path_colour == 'wild' else F.col[v]
            elif path_colour != 'wild' and cur not in F.col:
                col[cur] = col[cur] | F.col[v]
            prev = cur
    if mode == 'dir':
        signed = base + [bar(z) for z in base]
    else:
        signed = list(base)
    # shadows with closets (single_output: one shadow chain + closet per colour)
    gammas = sorted(C, key=repr) if single_output else [None]
    g0 = gammas[0]
    if single_output:
        for x in col:
            if x not in F.col:
                col[x] = frozenset([g0])
    for u in (F.V if shadows else []):
      for g in gammas:
        Cg = C if g is None else frozenset([g])
        for y in Y:
            K = ('K', u, y) if g is None else ('K', u, y, g); col[K] = Cg
            for z in base:
                beams.add((K, z, K))
            prev = u
            for t in range(1, T + 1):
                q = ('q', u, y, t) if g is None else ('q', u, y, t, g); col[q] = Cg
                beams.add((prev, y if t == 1 else clock(t, mode), q))
                expected = clock(t + 1, mode)
                for w in signed:
                    if w == expected:
                        continue
                    if mode == 'dir' and isinstance(w, tuple) and w[0] == '~':
                        beams.add((K, w[1], q))      # crossing q -> K reads ~z
                    else:
                        beams.add((q, w, K))
                prev = q
    # closets at original vertices
    for u in (F.V if closets else []):
      for g in gammas:
        K = ('K0', u) if g is None else ('K0', u, g); col[K] = C if g is None else frozenset([g])
        for z in base:
            beams.add((K, z, K))
        if mode == 'dir':
            for z in base:
                beams.add((K, z, u))                # u -> K reads ~z
        else:
            for z in clocks:
                beams.add((u, z, K))
    E = set()
    for (a, z, b) in beams:
        if mode == 'dir':
            E.add((a, z, b)); E.add((b, bar(z), a))
        else:
            E.add((a, z, b)); E.add((b, z, a))
    V = list(col.keys())
    W = Filter(V, F.V0, signed, E, col, C)
    meta = {'F1': F, 'drawing': D, 'times': times, 'T': T, 'mode': mode,
            'beams': beams, 'Y': Y, 'clocks': clocks}
    return W, meta


def h_block(y, T, mode):
    return [y] + [clock(t, mode) for t in range(2, T + 2)]
