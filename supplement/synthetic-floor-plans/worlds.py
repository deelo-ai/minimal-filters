"""Robot worlds -> combinatorial filters (written from scratch for track robot-case).

FLOOR-PLAN FORMAT (ASCII grid).
  '#'          wall
  '.'          free floor
  'A'..'Z'     free floor carrying a zone tag (the region's zone = its tag letters)
  'a'..'z'     a doorway with a threshold/beam detector of TYPE = that letter (two-way)
  '>' '<' '^' 'v'  a one-way doorway (type 'g', a turnstile / exit-only door), crossable
               only in the arrow direction
A doorway cell must have exactly two free non-door 4-neighbours, opposite each other.
Regions = connected components of free non-door cells (flood fill).  The derived filter has
regions as vertices; crossing doorway d from region R to region R' is the transition
R --obs--> R' where
  sensing='type'     obs = type                       (undirected, anonymous detectors)
  sensing='compass'  obs = type + heading (N/E/S/W)   (directional: robot knows its heading)
  sensing='id'       obs = unique id of the doorway (+ heading)  (no aliasing at all)
Motion inside a region is unobserved (Tovar et al. 2014; LaValle 2012 'Sensing and
filtering'; Zhang-Shell 2021 Fig. 1).  Unknown start: V0 = all regions (global
localisation) unless a start tag is given.
"""
from collections import deque
import sys

import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))
from filters import Filter  # noqa: E402

DIRS = {"N": (-1, 0), "S": (1, 0), "E": (0, 1), "W": (0, -1)}
ONEWAY = {">": "E", "<": "W", "^": "N", "v": "S"}


class World:
    def __init__(self, grid, name="world", gate_types=None):
        self.name = name
        self.gate_types = dict(gate_types or {})   # (r,c) -> detector type of a one-way gate
        w = max(len(r) for r in grid)
        self.grid = [r.ljust(w, "#") for r in grid]
        self.H, self.W = len(self.grid), w
        self._parse()

    def ch(self, r, c):
        if 0 <= r < self.H and 0 <= c < self.W:
            return self.grid[r][c]
        return "#"

    def _isdoor(self, x):
        return x.islower() or x in ONEWAY

    def _isfree(self, x):
        return x == "." or x.isupper()

    def _parse(self):
        reg = {}
        nreg = 0
        for r in range(self.H):
            for c in range(self.W):
                if self._isfree(self.ch(r, c)) and (r, c) not in reg:
                    dq = deque([(r, c)])
                    reg[(r, c)] = nreg
                    while dq:
                        a, b = dq.popleft()
                        for dr, dc in DIRS.values():
                            t = (a + dr, b + dc)
                            if self._isfree(self.ch(*t)) and t not in reg:
                                reg[t] = nreg
                                dq.append(t)
                    nreg += 1
        self.cell_region = reg
        self.n = nreg
        self.cells = [[] for _ in range(nreg)]
        for x, i in reg.items():
            self.cells[i].append(x)
        self.tags = [sorted({self.ch(*x) for x in self.cells[i] if self.ch(*x).isupper()})
                     for i in range(nreg)]
        self.doors = []  # (id, type, (r,c), regionA, regionB, dirAtoB, oneway)
        for r in range(self.H):
            for c in range(self.W):
                x = self.ch(r, c)
                if not self._isdoor(x):
                    continue
                nb = {d: (r + dr, c + dc) for d, (dr, dc) in DIRS.items()
                      if self._isfree(self.ch(r + dr, c + dc))}
                if set(nb) == {"W", "E"}:
                    a, b, d = reg[nb["W"]], reg[nb["E"]], "E"
                elif set(nb) == {"N", "S"}:
                    a, b, d = reg[nb["N"]], reg[nb["S"]], "S"
                else:
                    raise ValueError(f"bad doorway at {(r, c)} in {self.name}: {sorted(nb)}")
                if x in ONEWAY:
                    want = ONEWAY[x]
                    if want == d:
                        ow = "AtoB"
                    elif want == {"E": "W", "S": "N"}[d]:
                        ow = "BtoA"
                    else:
                        raise ValueError(f"one-way arrow across the door axis at {(r, c)}")
                    typ = self.gate_types.get((r, c), "g")
                else:
                    ow, typ = None, x
                self.doors.append((len(self.doors), typ, (r, c), a, b, d, ow))

    def crossings(self):
        """(from_region, to_region, door, heading) for every physically possible crossing."""
        opp = {"E": "W", "W": "E", "N": "S", "S": "N"}
        out = []
        for (i, typ, pos, a, b, d, ow) in self.doors:
            if ow in (None, "AtoB"):
                out.append((a, b, i, d))
            if ow in (None, "BtoA"):
                out.append((b, a, i, opp[d]))
        return out

    def filter(self, sensing="compass", task="room", start="all", restricted="X"):
        tr = []
        orient = getattr(self, "orient", {})
        for (u, v, i, hd) in self.crossings():
            typ = self.doors[i][1]
            canon = hd == self.doors[i][5]          # crossing A->B (W->E or N->S)
            plus = canon if orient.get(i, 1) == 1 else not canon
            if sensing == "type":
                y = typ
            elif sensing == "compass":
                y = typ + hd
            elif sensing == "directional":   # installed two-beam units: type + crossing sense
                y = typ + ("+" if plus else "-")
            elif sensing == "id":
                y = f"d{i}{hd}"
            elif sensing == "id_undirected":
                y = f"d{i}"
            else:
                raise ValueError(sensing)
            tr.append((u, y, v))
        col = {v: self.task_colours(v, task, restricted) for v in range(self.n)}
        if start == "all":
            V0 = list(range(self.n))
        else:
            V0 = [v for v in range(self.n) if start in self.tags[v]]
        C = sorted({o for s in col.values() for o in s})
        Y = sorted({y for (_, y, _) in tr})
        return Filter.from_transitions(tr, V0, col, states=list(range(self.n)),
                                       observations=Y, colour_set=C)

    def task_colours(self, v, task, restricted="X"):
        if task == "room":
            return {f"R{v}"}
        if task == "zone":
            return {("Z" + "".join(self.tags[v])) if self.tags[v] else "Zcorr"}
        if task == "restricted":
            return {"in" if restricted in self.tags[v] else "out"}
        if task.startswith("zones:"):   # zones:ABC -> zone if tagged with one of these, else 'other'
            keep = [t for t in self.tags[v] if t in task[6:]]
            return {keep[0] if keep else "other"}
        raise ValueError(task)

    def render(self):
        return "\n".join(self.grid)


# ---------------------------------------------------------------------------
# hand-made floor plans
# ---------------------------------------------------------------------------

MAPS = {}

# Office floor: a corridor with offices on both sides, a kitchen, two stairwells, a lab
# (restricted 'X').  Door types: o = office door, c = corridor fire-door beam, s = stair door.
MAPS["office"] = [
    "#####################",
    "#AAA#BBB#CCC#DDD#XXX#",
    "#AAA#BBB#CCC#DDD#XXX#",
    "##o###o###o###o###o##",
    "#...........c.......#",
    "##o###o###o###o###s##",
    "#EEE#FFF#GGG#HHH#S.S#",
    "#EEE#FFF#GGG#HHH#S.S#",
    "#####################",
]
# Office with a ring corridor around a lab core X (two lab doors), corridor split into four
# segments by fire-door beams 'c'.
MAPS["office_loop"] = [
    "###################",
    "#AAA#BBB#CCC#DDD###",
    "#AAA#BBB#CCC#DDD###",
    "##o###o###o###o####",
    "#.......c.........#",
    "#.#####o#########.#",
    "#.#XXXXXXXXXXXXX#.#",
    "#c#XXXXXXXXXXXXX#c#",
    "#.#####o#########.#",
    "#.......c.........#",
    "##o###o###o###o####",
    "#EEE#FFF#GGG#HHH###",
    "#EEE#FFF#GGG#HHH###",
    "###################",
]
# Warehouse: 4 parallel aisles between racks, top and bottom cross-aisles split by beams
# 'x'; beams 'a' at both ends of every aisle; packing area P behind door 'p'.
MAPS["warehouse"] = [
    "###############",
    "#PPPPPPPPPPPPP#",
    "###p###########",
    "#......x......#",
    "#a###a###a###a#",
    "#.###.###.###.#",
    "#.###.###.###.#",
    "#a###a###a###a#",
    "#......x......#",
    "###############",
]
# Hospital wing: wards off a corridor, a lobby L, and an isolation suite X that can only be
# entered from the corridor (gate 'v' at the top) and only left to the service corridor
# (gate 'v' at the bottom), which leads back to the lobby through beam 'c'.
MAPS["hospital"] = [
    "########################",
    "#AAA#BBB#NNN#CCC#DDD####",
    "#AAA#BBB#NNN#CCC#DDD####",
    "##o###o###n###o###o#####",
    "#...........c.........##",
    "##o###o####l####o###v###",
    "#EEE#FFF#LLLLL#GGG#XXXX#",
    "#EEE#FFF#LLLLL#GGG#XXXX#",
    "#########LLLLL######v###",
    "#########LLLLLc.........",
    "########################",
]

FAMILY_NOTES = {
    "office": "corridor office, tree topology",
    "office_loop": "ring corridor around a lab core",
    "warehouse": "aisles between racks: grid of loops, strong symmetry",
    "hospital": "two wards, one-way airlock to isolation suite",
}


def world(name):
    return World(MAPS[name], name)


# ---------------------------------------------------------------------------
# parametric generators
# ---------------------------------------------------------------------------

def office_corridor(m, door_types="o", corridor_beams=0, lab=True):
    """Corridor of m offices on each side (3x2 each); door types cycle through door_types;
    'corridor_beams' fire-door beams (type 'c') split the corridor evenly."""
    W = 4 * m + 1
    top1 = "#" + "".join(chr(65 + (i % 26)) * 3 + "#" for i in range(m))
    bot1 = "#" + "".join(chr(65 + ((i + m) % 26)) * 3 + "#" for i in range(m))
    if lab:
        top1 = top1[:-4] + "XXX#"
    dt = list(door_types)
    td = "#" + "".join("#" + dt[i % len(dt)] + "##" for i in range(m))
    bd = "#" + "".join("#" + dt[(i + m) % len(dt)] + "##" for i in range(m))
    cor = ["."] * (W - 2)
    for j in range(1, corridor_beams + 1):
        pos = round(j * (W - 2) / (corridor_beams + 1))
        pos = pos if pos % 4 != 1 else pos + 1  # not under a door column (grid col = pos+1)
        cor[min(pos, W - 3)] = "c"
    g = ["#" * W, top1, top1, td, "#" + "".join(cor) + "#", bd, bot1, bot1, "#" * W]
    return World(g, f"office_corridor_m{m}_t{door_types}_c{corridor_beams}")


def warehouse(aisles, rack_len=2, cross=True):
    """aisles vertical aisles (between racks), top and bottom cross-aisles, beams 'a' at
    both ends of every aisle, optional mid beams 'x' on the cross-aisles."""
    W = 4 * aisles - 1
    top = ["." for _ in range(W - 2)]
    if cross and aisles >= 2:
        top[4 * (aisles // 2) - 2] = "x"   # grid column 4*(aisles//2)-1: a rack column
    g = ["#" * W, "#" + "".join(top) + "#"]
    ends = "#" + "".join(("a###" if i < aisles - 1 else "a") for i in range(aisles)) + "#"
    mid = "#" + "".join(("." + "###" if i < aisles - 1 else ".") for i in range(aisles)) + "#"
    g += [ends] + [mid] * rack_len + [ends]
    g += ["#" + "".join(top) + "#", "#" * W]
    return World(g, f"warehouse_a{aisles}_r{rack_len}")


if __name__ == "__main__":
    for k in MAPS:
        w = world(k)
        F = w.filter()
        print(k, "regions", w.n, "doors", len(w.doors), "obs", len(F.Y), "tags", w.tags)
    for m in (3, 5):
        w = office_corridor(m, "oo", 1)
        print(w.render())
        print(w.n, len(w.doors))
    w = warehouse(4)
    print(w.render(), w.n, len(w.doors))


# ---------------------------------------------------------------------------
# world modifications (aliasing level, irreversibility)
# ---------------------------------------------------------------------------

def _with_doors(w, newchar, suffix, keep_types=False):
    g = [list(r) for r in w.grid]
    gt = dict(w.gate_types)
    for (i, typ, (r, c), a, b, d, ow) in w.doors:
        if i in newchar:
            g[r][c] = newchar[i]
            if keep_types:
                gt[(r, c)] = typ
    w2 = World(["".join(r) for r in g], w.name + suffix, gt)
    if hasattr(w, "orient"):
        w2.orient = w.orient
    return w2


def retype(w, t, seed=0):
    """Re-assign door types: t = number of detector types, assigned uniformly at random
    (seeded); t = 'keep' leaves them.  One-way gates are left alone."""
    import random
    rng = random.Random(seed)
    letters = "abcdefghijklmnopqrstuvwxyz"
    two = [d for d in w.doors if d[6] is None]
    if t == "distinct":
        assert len(two) <= 26
        nc = {d[0]: letters[k] for k, d in enumerate(two)}
    else:
        nc = {d[0]: letters[rng.randrange(int(t))] for d in two}
    return _with_doors(w, nc, f"_t{t}s{seed}")


def make_oneway(w, frac, seed=0):
    """Turn a random fraction of the two-way doors into one-way gates (random direction),
    keeping each gate's detector type.  Connectivity is not enforced (global localisation
    does not need strong connectivity)."""
    import random
    rng = random.Random(seed)
    two = [d for d in w.doors if d[6] is None]
    k = round(frac * len(two))
    pick = rng.sample(two, k)
    nc = {}
    for (i, typ, pos, a, b, d, ow) in pick:
        fwd = rng.random() < 0.5
        nc[i] = {("E", True): ">", ("E", False): "<", ("S", True): "v", ("S", False): "^"}[(d, fwd)]
    return _with_doors(w, nc, f"_ow{frac}s{seed}", keep_types=True)
