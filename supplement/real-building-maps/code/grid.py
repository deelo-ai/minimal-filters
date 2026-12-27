"""Grid robots on real maps (contact/bump sensing), for track robot-real.

Cells of size `cell_m`; a cell is free iff >= 60% of its pixels are free in the map (the
segmented label image); its room = majority room label.  Two standard minimal-sensing robots:
  crash : actions N/E/S/W 'drive until contact' (O'Kane-LaValle 2007 robot with compass and
          contact sensor; Erdmann-Mason sensorless manipulation).  Observation = action name
          (the contact always happens).  Deterministic motion.
  step  : actions N/E/S/W one cell; observation = (action, bump?) ; bump iff the target cell is
          blocked (the robot stays).
  +room : additionally the robot senses the room label class on every step? (not used)
Unknown start: V0 = all free cells.  Task: room identity (union semantics).
"""
import sys
import numpy as np
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
from filters import Filter  # noqa: E402

D = {"N": (-1, 0), "S": (1, 0), "E": (0, 1), "W": (0, -1)}


def coarsen(lab, res, cell_m=1.0, frac=0.6):
    k = max(1, int(round(cell_m / res)))
    H, W = lab.shape[0] // k, lab.shape[1] // k
    cells = {}
    for i in range(H):
        for j in range(W):
            blk = lab[i * k:(i + 1) * k, j * k:(j + 1) * k]
            fr = (blk > 0).mean()
            if fr >= frac:
                vals = np.bincount(blk[blk > 0].ravel())
                cells[(i, j)] = int(np.argmax(vals))
    # keep the largest 4-connected component
    seen, best = set(), []
    for c in cells:
        if c in seen:
            continue
        comp, st = [c], [c]
        seen.add(c)
        while st:
            x = st.pop()
            for d in D.values():
                y = (x[0] + d[0], x[1] + d[1])
                if y in cells and y not in seen:
                    seen.add(y); comp.append(y); st.append(y)
        if len(comp) > len(best):
            best = comp
    return {c: cells[c] for c in best}


def grid_filter(cells, mode="crash"):
    tr = []
    for c in cells:
        for a, d in D.items():
            if mode == "crash":
                x = c
                while (x[0] + d[0], x[1] + d[1]) in cells:
                    x = (x[0] + d[0], x[1] + d[1])
                tr.append((c, a, x))
            elif mode == "step":
                y = (c[0] + d[0], c[1] + d[1])
                if y in cells:
                    tr.append((c, a + "+", y))
                else:
                    tr.append((c, a + "!", c))
            else:
                raise ValueError(mode)
    V = sorted(cells)
    col = {c: {"r%d" % cells[c]} for c in V}
    Ys = sorted({y for _, y, _ in tr})
    C = sorted({o for s in col.values() for o in s})
    return Filter.from_transitions(tr, V, col, states=V, observations=Ys, colour_set=C)
