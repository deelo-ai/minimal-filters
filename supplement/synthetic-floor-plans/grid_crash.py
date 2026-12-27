"""Controlled grid robot on a floor plan (Model B, track robot-case).

Cells = free cells of a worlds.MAPS plan (doorway cells are free cells too).  Actions:
  step  n/e/s/w : move one cell, or stay if blocked; the bump sensor reports m (moved) / b
  crash N/E/S/W : drive until blocked ("move until bump"); no other feedback
Optional zone sensor ('zone'): after every action it reports the zone tag of the new cell
(uppercase tag letter, '-' for untagged / corridor / doorway): e.g. a room-level WiFi or
RFID-tag reader.  Observation letter = action + bump bit + zone reading.
Start unknown (all cells).  Task 'room': report a region consistent with the history
(doorway cells count as both adjacent regions).  Every letter acts as a partial function on
cells, so the filter is a union of |V| DFAs (global localisation).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import worlds  # noqa: E402
from filters import Filter  # noqa: E402


def build(spec):
    if "grid" in spec:
        grid = spec["grid"]
    else:
        grid = worlds.MAPS[spec["map"]]
    w = worlds.World(grid, "tmp")
    H, W = w.H, w.W
    free = {(r, c) for r in range(H) for c in range(W) if w.ch(r, c) != "#"}
    region = {}
    for x, i in w.cell_region.items():
        region[x] = {f"R{i}"}
    for (i, typ, (r, c), a, b, d, ow) in w.doors:
        region[(r, c)] = {f"R{a}", f"R{b}"}

    def zone(x):
        ch = w.ch(*x)
        return ch if ch.isupper() else "-"
    acts = spec.get("actions", "both")
    sens = spec.get("sensor", "none")
    tr = []
    for x in free:
        moves = []
        if acts in ("step", "both"):
            for a, (dr, dc) in zip("nesw", (worlds.DIRS[k] for k in "NESW")):
                t = (x[0] + dr, x[1] + dc)
                if t in free:
                    moves.append((a + "m", t))
                else:
                    moves.append((a + "b", x))
        if acts in ("crash", "both"):
            for a in "NESW":
                dr, dc = worlds.DIRS[a]
                t = x
                while (t[0] + dr, t[1] + dc) in free:
                    t = (t[0] + dr, t[1] + dc)
                moves.append((a, t))
        for (lab, t) in moves:
            y = lab + (zone(t) if sens == "zone" else "")
            tr.append((x, y, t))
    if spec.get("task", "room") == "cell":
        col = {x: {f"c{x[1]:03d}"} for x in free}
    elif spec.get("task", "room") == "room":
        col = {x: region[x] for x in free}
    else:
        col = {x: {zone(x)} for x in free}
    C = sorted({o for s in col.values() for o in s})
    Y = sorted({y for (_, y, _) in tr})
    return Filter.from_transitions(tr, sorted(free), col, states=sorted(free), observations=Y,
                                   colour_set=C)


CORRIDOR = ["#" * 14, "#AAA.BBB.CCC.#", "#" * 14]


def corridor_grid(n, seed, density=0.3):
    """1 x n corridor; each cell carries landmark tag 'L' with prob. density (seeded)."""
    import random
    rng = random.Random(seed)
    row = "".join("L" if rng.random() < density else "." for _ in range(n))
    return ["#" * (n + 2), "#" + row + "#", "#" * (n + 2)]


def thmc_corridor(F):
    """Theorem C estimator on a 1-row grid: order = column.  Returns (#estimator states
    reachable along L(F), #beliefs) after checking monotonicity and the invariant."""
    from collections import deque
    order = sorted(F.V, key=lambda x: x[1])
    rank = {v: i for i, v in enumerate(order)}
    Ys = sorted(F.Y)
    f = {}
    for y in Ys:
        fy = {}
        for v in F.V:
            t = F.succ(v, y)
            assert len(t) <= 1
            if t:
                fy[rank[v]] = rank[next(iter(t))]
        ks = sorted(fy)
        assert all(fy[a] <= fy[b] for a, b in zip(ks, ks[1:])), "not monotone"
        f[y] = fy
    B0 = frozenset(rank[v] for v in F.V0)
    st0 = (B0, B0 | {0})
    seen = {st0}; dq = deque([st0]); A_states = {st0[1]}; Bs = {B0}
    cols = {rank[v]: F.c[v] for v in F.V}
    while dq:
        B, A = dq.popleft()
        assert max(A) in B, "output not consistent"
        for y in Ys:
            B2 = frozenset(f[y][x] for x in B if x in f[y])
            if not B2:
                continue
            A2 = frozenset(f[y][x] for x in A if x in f[y]) | {0}
            if (B2, A2) not in seen:
                seen.add((B2, A2)); dq.append((B2, A2)); A_states.add(A2); Bs.add(B2)
    return len(A_states), len(Bs)
