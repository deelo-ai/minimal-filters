"""Random floor plans by binary space partitioning (track robot-case, from scratch).

random_building(rooms, seed, types, loops, oneway):
  * a rectangle of size about (3*sqrt(rooms)+1)^2 cells is split recursively (largest room
    first, random axis/position, minimum room side 2) until `rooms` rooms exist;
  * candidate doorways = interior wall cells with exactly two opposite free neighbours in
    different rooms;
  * a random spanning tree of the room-adjacency graph gets one doorway per edge (the
    building is connected); every further adjacent pair gets a doorway with prob. `loops`;
  * each doorway gets a detector type uniformly from the first `types` letters
    (types='distinct' gives every door its own type); a fraction `oneway` becomes one-way;
  * zone tags: the quadrant of the room centre (A,B,C,D); one random room is the
    restricted room X.
"""
import math
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import worlds  # noqa: E402


def _split(rng, rooms_target, H, W):
    rects = [(1, 1, H - 2, W - 2)]   # inclusive free-cell rectangles
    walls = set()
    tries = 0
    while len(rects) < rooms_target and tries < 10000:
        tries += 1
        rects.sort(key=lambda r: (r[2] - r[0] + 1) * (r[3] - r[1] + 1))
        r0, c0, r1, c1 = rects[-1] if rng.random() < 0.7 else rng.choice(rects)
        h, w = r1 - r0 + 1, c1 - c0 + 1
        vert = (w > h) if abs(w - h) > 1 else (rng.random() < 0.5)
        if vert and w >= 5:
            k = rng.randint(c0 + 2, c1 - 2)
            rects.remove((r0, c0, r1, c1))
            rects += [(r0, c0, r1, k - 1), (r0, k + 1, r1, c1)]
            walls |= {(r, k) for r in range(r0, r1 + 1)}
        elif (not vert) and h >= 5:
            k = rng.randint(r0 + 2, r1 - 2)
            rects.remove((r0, c0, r1, c1))
            rects += [(r0, c0, k - 1, c1), (k + 1, c0, r1, c1)]
            walls |= {(k, c) for c in range(c0, c1 + 1)}
    return rects, walls


def random_building(rooms, seed, types=2, loops=0.0, oneway=0.0):
    rng = random.Random(seed)
    side = int(3 * math.sqrt(rooms)) + 3
    H, W = side, side + rng.randint(0, side // 2)
    rects, walls = _split(rng, rooms, H, W)
    g = [["#"] * W for _ in range(H)]
    for (r0, c0, r1, c1) in rects:
        for r in range(r0, r1 + 1):
            for c in range(c0, c1 + 1):
                g[r][c] = "."
    for (r, c) in walls:
        g[r][c] = "#"
    # tags
    rid = {}
    for i, (r0, c0, r1, c1) in enumerate(rects):
        for r in range(r0, r1 + 1):
            for c in range(c0, c1 + 1):
                if g[r][c] == ".":
                    rid[(r, c)] = i
    x_room = rng.randrange(len(rects))
    for i, (r0, c0, r1, c1) in enumerate(rects):
        cr, cc = (r0 + r1) / 2, (c0 + c1) / 2
        tag = "X" if i == x_room else "ABCD"[(cr > H / 2) * 2 + (cc > W / 2)]
        for r in range(r0, r1 + 1):
            for c in range(c0, c1 + 1):
                if g[r][c] == ".":
                    g[r][c] = tag
    # candidate doorways
    cand = {}
    for r in range(1, H - 1):
        for c in range(1, W - 1):
            if g[r][c] != "#":
                continue
            fr = {d: (r + dr, c + dc) for d, (dr, dc) in worlds.DIRS.items()
                  if g[r + dr][c + dc] != "#"}
            if set(fr) in ({"W", "E"}, {"N", "S"}):
                a, b = (rid[x] for x in fr.values())
                if a != b:
                    cand.setdefault((min(a, b), max(a, b)), []).append((r, c))
    pairs = sorted(cand)
    rng.shuffle(pairs)
    parent = list(range(len(rects)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    chosen = []
    for p in pairs:
        a, b = find(p[0]), find(p[1])
        if a != b:
            parent[a] = b
            chosen.append(p)
        elif rng.random() < loops:
            chosen.append(p)
    letters = "abcdefghijklmnopqrstuvwxyz"
    for k, p in enumerate(chosen):
        r, c = rng.choice(cand[p])
        if types == "distinct":
            g[r][c] = letters[k % 26]
        else:
            g[r][c] = letters[rng.randrange(int(types))]
    w = worlds.World(["".join(row) for row in g], f"bsp_r{rooms}_s{seed}_t{types}_l{loops}")
    assert w.n == len(rects), (w.n, len(rects))
    if oneway:
        w = worlds.make_oneway(w, oneway, seed)
    return w


if __name__ == "__main__":
    for s in range(3):
        w = random_building(int(sys.argv[1]) if len(sys.argv) > 1 else 12, s, 2, 0.3)
        print(w.render())
        print(w.n, "rooms", len(w.doors), "doors")
