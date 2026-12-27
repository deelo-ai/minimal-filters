"""Geometric realisation of planar_world(F) as an occupancy grid with beams, and an
independent re-derivation of the filter from the grid by flood fill.

Grid world model: free cells of Z^2; the robot moves between 4-adjacent free cells;
a beam is a labelled (directional: oriented) cell edge between two free cells.  Regions =
connected components of free cells under non-beam adjacencies.  Crossing a beam from
cell a to cell b reads its label (directional: label if a->b is its orientation, else
~label).  The derived filter has the regions as vertices.

realize(W, meta) builds the grid from the abstract world (it only uses the drawing, the
times, the labels and the gadget specification; region names are attached to cells only
to compare at the end).  derive(grid) recomputes the filter from cells and beams alone.
"""
from collections import defaultdict, deque
from world import clock, bar


def realize(W, meta, S=6):
    D = meta['drawing']; T = meta['T']; mode = meta['mode']; F1 = meta['F1']
    edges = D['edges']; ports = D['ports']; h = D['h']; order = D['order']; times = meta['times']
    Y = meta['Y']; clocks = meta['clocks']; base = Y + clocks
    signed = base + [bar(z) for z in base] if mode == 'dir' else list(base)
    cell = {}        # (x,y) -> intended region name
    beams = {}       # frozenset({a,b}) -> (label, (from,to))  oriented from->to
    def free(c, name):
        assert c not in cell or cell[c] == name, ('overlap', c, cell.get(c), name)
        cell[c] = name
    def beam(a, b, lab):
        assert abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1
        k = frozenset((a, b)); assert k not in beams, ('double beam', a, b)
        beams[k] = (lab, (a, b))
    B0 = (T + 3) // S + 2        # vertical slack below the lowest track
    Ytr = lambda hh: S * (hh + B0)
    # ---- extra bottom ports: per vertex |Y| shadow columns + one closet block
    Vord = D['order_vertices']
    shadow_w = 8; closet_w = max(2 * len(signed), 4 * len(base)) + 8
    # box extents (top ports already in D['boxes'] in unscaled units)
    xshift = 0; boxx = {}; xmap = {}
    for v in Vord:
        lo, hi = D['boxes'][v]
        x0 = S * lo + xshift
        x1 = S * hi + xshift
        bottom = x1 + 2
        boxx[v] = [x0, None, bottom]
        width_extra = len(Y) * shadow_w + closet_w + 4
        xshift += width_extra
        boxx[v][1] = bottom + width_extra - 2
    # remap top ports with the shift
    def portx(k, end):
        v = edges[k][0] if end == 'tail' else edges[k][2]
        lo, hi = D['boxes'][v]
        return boxx[v][0] + S * (ports[(k, end)] - lo)
    for v in Vord:
        for x in range(boxx[v][0], boxx[v][1] + 1):
            free((x, 0), v)
    # ---- edge corridors
    crosscell = {}
    for k, (u, y, v) in enumerate(edges):
        xt, xh = portx(k, 'tail'), portx(k, 'head'); yy = Ytr(h[k])
        path = [(xt, j) for j in range(1, yy + 1)]
        step = 1 if xh > xt else -1
        path += [(x, yy) for x in range(xt + step, xh + step, step)] if xh != xt else []
        path += [(xh, j) for j in range(yy - 1, 0, -1)]
        # crossing cells and their times along this edge
        anchors = [(-1, 0)]          # (index in path, time)  box at time 0
        for (p, X, role) in order.get(k, []):
            a, end, b, (cx, cyy) = X
            if role == 'V':
                c = (portx(a, end), Ytr(h[b]))
            else:
                c = (portx(a, end), Ytr(h[b]))
            idx = path.index(c)
            assert idx > anchors[-1][0], 'crossings out of order'
            anchors.append((idx, times[(k, X)]))
            crosscell[c] = ('J', a, end, b)
        anchors.append((len(path), T + 1))
        # region names for every corridor cell, and beams
        names = {}
        for i in range(len(anchors) - 1):
            (ia, ta), (ib, tb) = anchors[i], anchors[i + 1]
            d = tb - ta; gaps = ib - ia     # edges between cell ia and ib
            assert gaps >= d, ('not enough room', k, ia, ib, d)
            # put the d beams on consecutive edges in the middle of the segment
            first = ia + (gaps - d) // 2
            cuts = list(range(first, first + d))   # beam between path[c] and path[c+1]
            t = ta
            for j in range(ia + 1, ib):
                if j - 1 in cuts:
                    t += 1
                names[j] = t
            for c in cuts:
                tt = ta + 1 + cuts.index(c)
                a_cell = path[c] if c >= 0 else (xt, 0)
                b_cell = path[c + 1] if c + 1 < len(path) else (xh, 0)
                lab = y if tt == 1 else clock(tt, mode)
                beam(a_cell, b_cell, lab)
        def P(t):
            if t == 0: return u
            if t == T + 1: return v
            for (kk, X), tt in times.items():
                if kk == k and tt == t:
                    return ('J', X[0], X[1], X[2])
            return ('p', k, t)
        for j in range(len(path)):
            t = names.get(j)
            if t is None:
                # anchor cell (junction)
                t = [tt for (ii, tt) in anchors if ii == j][0]
            free(path[j], P(t))
    # ---- shadows, shadow closets, vertex closets (below the box row)
    def ring(xc, yc, K, lab, ori):
        """3x3 ring of cells around the obstacle (xc,yc) attached to K; one beam on it"""
        cells = [(xc + dx, yc + dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0)]
        for c in cells:
            free(c, K)
        beam((xc - 1, yc + 1), (xc, yc + 1), lab)
    for v in Vord:
        x0 = boxx[v][2]
        for iy, y in enumerate(Y):
            col = x0 + iy * shadow_w
            K = ('K', v, y)
            # chain
            rows = []
            yc = -1
            for t in range(1, T + 1):
                expected = clock(t + 1, mode)
                doors = [w for w in signed if w != expected]
                L = 2 * len(doors) + 1
                piece = [(col, yc - j) for j in range(L)]
                for c in piece:
                    free(c, ('q', v, y, t))
                # beam into this piece from the previous one
                above = (col, yc + 1)
                beam(above, (col, yc), y if t == 1 else clock(t, mode))
                for i, w in enumerate(doors):
                    pc = (col, yc - 1 - 2 * i); dc = (col + 1, yc - 1 - 2 * i)
                    free(dc, K)
                    free((col + 2, yc - 1 - 2 * i), K)
                    if mode == 'dir' and isinstance(w, tuple) and w[0] == '~':
                        beam(dc, pc, w[1])      # crossing q->K reads ~label
                    else:
                        beam(pc, dc, w)
                rows.append((yc - L + 1, yc))
                yc -= L
                if t < T:
                    pass
            # K strip at col+2 spanning the whole chain, plus rings
            for j in range(min(yc + 1, -7 - 4 * len(base)), -1):
                free((col + 2, j), K)
            for i, z in enumerate(base):
                ring(col + 4, -5 - 4 * i, K, z, None)
                # connect ring to strip: ring cell (col+3, ...) is adjacent to strip col+2
        # vertex closet: doors from the box at row -1, strip at row -2..
        xk = x0 + len(Y) * shadow_w
        K = ('K0', v)
        doorlabs = base if mode == 'dir' else clocks
        for i, z in enumerate(doorlabs):
            dc = (xk + 2 * i, -1)
            free(dc, K)
            if mode == 'dir':
                beam(dc, (xk + 2 * i, 0), z)     # oriented K -> u ; u->K reads ~z
            else:
                beam((xk + 2 * i, 0), dc, z)
        for x in range(xk, xk + max(2 * len(doorlabs), 4 * len(base) + 3)):
            free((x, -2), K)
        for i, z in enumerate(base):
            ring(xk + 1 + 4 * i, -4, K, z, None)
    return {'cell': cell, 'beams': beams, 'mode': mode}


def derive(G):
    """recompute regions and the filter's transitions from the grid alone"""
    cell = G['cell']; beams = G['beams']; mode = G['mode']
    comp = {}; n = 0
    for c in cell:
        if c in comp:
            continue
        comp[c] = n; dq = deque([c])
        while dq:
            a = dq.popleft()
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                b = (a[0] + d[0], a[1] + d[1])
                if b in cell and b not in comp and frozenset((a, b)) not in beams:
                    comp[b] = n; dq.append(b)
        n += 1
    E = set()
    for k, (lab, (a, b)) in beams.items():
        assert a in cell and b in cell
        ra, rb = comp[a], comp[b]
        if mode == 'dir':
            E.add((ra, lab, rb)); E.add((rb, bar(lab), ra))
        else:
            E.add((ra, lab, rb)); E.add((rb, lab, ra))
    return comp, n, E


def compare(W, G):
    comp, n, E = derive(G)
    cell = G['cell']
    name_of = {}
    for c, r in comp.items():
        nm = cell[c]
        if r in name_of:
            assert name_of[r] == nm, ('region with two names', name_of[r], nm)
        name_of[r] = nm
    assert len(set(name_of.values())) == n, 'one name spread over two regions'
    assert set(name_of.values()) == set(W.V), (set(W.V) ^ set(name_of.values()))
    E2 = {(name_of[a], z, name_of[b]) for (a, z, b) in E}
    assert E2 == W.E, ('transition mismatch', len(E2 - W.E), len(W.E - E2), list(E2 - W.E)[:3], list(W.E - E2)[:3])
    return n, len(cell), len(G['beams'])
