"""Segmented loop / corridor floor plans (track robot-case).

ring_world(n_seg, pattern, closed=True, seglen=5, oneway_beams=False):
  A rectangular corridor loop (width 1) around a solid core.  Identical fire-door beams
  'c' split it into n_seg segments.  Segment i has a side office (door type 'o', 3x2 room
  on the outer side) iff pattern[i] == '1'.  closed=False puts one wall cell into the loop
  (inside segment 0), turning the loop into a linear corridor: identical map otherwise.
  oneway_beams=True makes every beam a one-way gate in the clockwise direction.
Everything is derived by worlds.World (flood fill), so the filter is the beam-world filter
of the drawn map, with compass headings that change around the loop.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import worlds  # noqa: E402


def ring_world(n_seg, pattern, closed=True, seglen=5, oneway_beams=False):
    assert len(pattern) == n_seg
    P = n_seg * seglen                        # perimeter length in cells (approx.)
    # rectangle with corridor rows/cols; sides as equal as possible
    side_h = max(3, P // 4)
    side_w = max(3, (P - 2 * side_h) // 2)
    top, left = 6, 6
    bot, right = top + side_h, left + side_w
    H, W = bot + 7, right + 7
    g = [["#"] * W for _ in range(H)]
    per = []
    per += [(top, c) for c in range(left, right)]
    per += [(r, right) for r in range(top, bot)]
    per += [(bot, c) for c in range(right, left, -1)]
    per += [(r, left) for r in range(bot, top, -1)]
    for (r, c) in per:
        g[r][c] = "."
    corners = {(top, left), (top, right), (bot, right), (bot, left)}
    Pn = len(per)

    def outward(i):
        r, c = per[i]
        if r == top and c not in (left, right):
            return (-1, 0)
        if r == bot and c not in (left, right):
            return (1, 0)
        if c == left and r not in (top, bot):
            return (0, -1)
        if c == right and r not in (top, bot):
            return (0, 1)
        return None
    # beam positions: as evenly spaced as possible, never at a corner or next to a corner
    beams = []
    for j in range(n_seg):
        i = round((j + 0.5) * Pn / n_seg)
        while per[i % Pn] in corners or any(per[(i + d) % Pn] in corners for d in (-1, 1)) \
                or (i % Pn) in beams:
            i += 1
        beams.append(i % Pn)
    seg_cells = []
    for j in range(n_seg):
        a, b = beams[j], beams[(j + 1) % n_seg]
        cells = []
        i = (a + 1) % Pn
        while i != b:
            cells.append(i)
            i = (i + 1) % Pn
        seg_cells.append(cells)
    used = set()
    placed = []
    for j in range(n_seg):
        if pattern[j] != "1":
            placed.append("0")
            continue
        ok = False
        for i in seg_cells[j][len(seg_cells[j]) // 2:] + seg_cells[j][:len(seg_cells[j]) // 2]:
            o = outward(i)
            if o is None:
                continue
            r, c = per[i]
            dr, dc = o
            door = (r + dr, c + dc)
            # room: 2 deep, 3 wide, beyond the door
            if dr:
                room = [(r + dr * k, c + e) for k in (2, 3) for e in (-1, 0, 1)]
            else:
                room = [(r + e, c + dc * k) for k in (2, 3) for e in (-1, 0, 1)]
            halo = {(x + a, y + b) for (x, y) in room + [door] for a in (-1, 0, 1)
                    for b in (-1, 0, 1)}
            if any(not (0 < x < H - 1 and 0 < y < W - 1) for (x, y) in halo):
                continue
            if halo & used:
                continue
            # the door's side neighbours must be walls: true unless the door is next to a
            # corridor cell, which happens only at corners (excluded by outward()).
            for (x, y) in room:
                g[x][y] = "R"
            g[door[0]][door[1]] = "o"
            used |= set(room) | {door}
            ok = True
            break
        placed.append("1" if ok else "0")
    for j, i in enumerate(beams):
        r, c = per[i]
        if oneway_beams:
            # clockwise direction at this cell = direction to per[i+1]
            r2, c2 = per[(i + 1) % Pn]
            g[r][c] = {(0, 1): ">", (0, -1): "<", (1, 0): "v", (-1, 0): "^"}[(r2 - r, c2 - c)]
        else:
            g[r][c] = "c"
    if not closed:
        cells = seg_cells[0]
        r, c = per[cells[0]] if pattern[0] == "1" else per[cells[len(cells) // 2]]
        # choose a cell of segment 0 not adjacent to its office door
        for i in cells:
            r, c = per[i]
            if per[i] not in corners and all(g[r + a][c + b] in ".#R" for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1))):
                break
        else:
            raise ValueError("no cell to cut the loop")
        g[r][c] = "#"
        cut = per.index((r, c))
    else:
        cut = 0
    w = worlds.World(["".join(row) for row in g],
                     f"{'ring' if closed else 'line'}{n_seg}_{''.join(placed)}{'_ow' if oneway_beams else ''}")
    # install every beam unit so that '+' means clockwise
    cw = {}
    for (i, typ, pos, a, b, d, ow) in w.doors:
        if typ == "c" or ow is not None:
            j = per.index(pos)
            r2, c2 = per[(j + 1) % Pn]
            hd = {(0, 1): "E", (0, -1): "W", (1, 0): "S", (-1, 0): "N"}[(r2 - pos[0], c2 - pos[1])]
            cw[i] = 1 if hd == d else -1
    w.orient = cw
    w.placed = "".join(placed)
    # position of every region along the loop, starting after the cut (for Theorem C)
    pidx = {x: k for k, x in enumerate(per)}
    pos = {}
    for v in range(w.n):
        ks = [(pidx[x] - cut) % Pn for x in w.cells[v] if x in pidx]
        if ks:
            pos[v] = min(ks)
    for (i, typ, dpos, a, b, d, ow) in w.doors:
        if typ == "o":
            room, corr = (a, b) if a not in pos else (b, a)
            near = [(pidx[(dpos[0] + dr, dpos[1] + dc)] - cut) % Pn
                    for dr, dc in worlds.DIRS.values() if (dpos[0] + dr, dpos[1] + dc) in pidx]
            pos[room] = near[0] + 0.5
    w.pos = pos
    return w


def pattern_for(n, seed):
    import random
    rng = random.Random(seed)
    while True:
        p = "".join(rng.choice("01") for _ in range(n))
        if "1" in p and "0" in p:
            return p


if __name__ == "__main__":
    w = ring_world(8, "10110010")
    print(w.render(), w.n, w.placed)
    w = ring_world(8, "10110010", closed=False)
    print(w.render(), w.n, w.placed)
    w = ring_world(6, "101100", oneway_beams=True)
    print(w.render(), w.n)
