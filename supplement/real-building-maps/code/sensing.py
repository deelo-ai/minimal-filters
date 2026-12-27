"""Region graph -> combinatorial filter (Zhang-Shell union semantics), for several standard
sensing models.  Written from scratch for track robot-real.

Robot model (Tovar et al. 2014; LaValle 2012; O'Kane-LaValle 2007): the robot moves freely
inside a room (unobserved) and its only observations are events at doorway crossings.
Unknown start (global localisation): V0 = all rooms.

Observation on crossing door e from room u into room v (sensing model `sens`):
  id        e                     unique, undirected beam at every doorway (Tovar et al.)
  iddir     (e, v)                unique directional beam: trivially localising (baseline)
  compass   heading of the crossing quantised to N/E/S/W (anonymous doorways, robot has a
            compass and detects doorway passage with its own range sensor)
  place     class of v: 'corridor' or room size class S/M/L (place categorisation on entry,
            Mozos et al.; here computed from the ground-truth geometry, i.e. a perfect classifier)
  pcompass  (heading, class of v)
  cat       HouseExpo room category of v (semantic room recognition), e.g. Bedroom
  ccompass  (heading, category of v)
  idP@q     unique beams on a random fraction q of doorways only (seeded); other crossings
            are silent.  Silent moves are eliminated by epsilon-closure (sound and exact:
            V(s) of the closed filter = epsilon-closure of the belief of the silent model).
Tasks (vertex colours):
  room      identity of the room (union semantics: report some room consistent with history)
  place     place class / category of the room
"""
import random
import sys

import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
from filters import Filter  # noqa: E402


def heading(nx, ny):
    # image coordinates: x to the right (E), y downwards (S)
    if abs(nx) >= abs(ny):
        return "E" if nx > 0 else "W"
    return "S" if ny > 0 else "N"


def place_class(r, deg):
    if r.get("cat") is not None:
        pass
    if r["elong"] >= 3.0 and deg >= 3 or deg >= 6:
        return "corr"
    a = r["area_m2"]
    return "S" if a < 12 else ("M" if a < 30 else "L")


def classes(g):
    deg = {r["id"]: 0 for r in g["rooms"]}
    for e in g["doors"]:
        deg[e["a"]] += 1
        deg[e["b"]] += 1
    return {r["id"]: place_class(r, deg[r["id"]]) for r in g["rooms"]}, deg


def crossings(g):
    """Yield (door index, from, to, heading) for both directions of every door."""
    for k, e in enumerate(g["doors"]):
        yield k, e["a"], e["b"], heading(e["nx"], e["ny"])
        yield k, e["b"], e["a"], heading(-e["nx"], -e["ny"])


def obs(g, sens, k, u, v, h, cls, cat):
    if sens == "id":
        return "d%d" % k
    if sens == "iddir":
        return "d%d>%d" % (k, v)
    if sens == "compass":
        return h
    if sens == "place":
        return cls[v]
    if sens == "pcompass":
        return h + ":" + cls[v]
    if sens == "cat":
        return cat[v]
    if sens == "ccompass":
        return h + ":" + cat[v]
    raise ValueError(sens)


def build_filter(g, sens="id", task="room", seed=0):
    cls, deg = classes(g)
    cat = {r["id"]: (r.get("cat") or cls[r["id"]]) for r in g["rooms"]}
    rooms = [r["id"] for r in g["rooms"]]
    silent = set()
    base = sens
    if sens.startswith("idP@"):
        q = float(sens[4:])
        rng = random.Random(seed)
        nd = len(g["doors"])
        inst = set(rng.sample(range(nd), max(0, round(q * nd))))
        silent = set(range(nd)) - inst
        base = "id"
    # epsilon closure over silent doors (undirected)
    adj = {r: set() for r in rooms}
    for k, e in enumerate(g["doors"]):
        if k in silent:
            adj[e["a"]].add(e["b"]); adj[e["b"]].add(e["a"])
    clo = {}
    for r in rooms:
        seen, st = {r}, [r]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y); st.append(y)
        clo[r] = seen
    tr = set()
    for k, u, v, h in crossings(g):
        if k in silent:
            continue
        y = obs(g, base, k, u, v, h, cls, cat)
        for w in clo[v]:
            tr.add((u, y, w))
    if task == "room":
        col = {r: {"r%d" % r} for r in rooms}
    elif task == "place":
        col = {r: {cat[r]} for r in rooms}
    else:
        raise ValueError(task)
    Ys = sorted({y for _, y, _ in tr})
    C = sorted({c for s in col.values() for c in s})
    return Filter.from_transitions(sorted(tr), rooms, col, states=rooms, observations=Ys,
                                   colour_set=C)
