"""Measure one (map, sensing, task) instance.  Prints one JSON line.

    python3 -I analyse_real.py OUTDIR 'SPEC_JSON' TIME_LIMIT FLAGS
SPEC: {"src": "ipa"|"he"|"graph", "map": name, "sens": ..., "task": "room"|"place", "seed": int}
FLAGS: subset of "u" (union min of F), "l" (min localisation reporter on the determinisation)

Quantities: n rooms, nd doors, Y symbols, reach = #nonempty reachable beliefs (naive belief
tracker), nsing = #reachable singleton beliefs (localisable rooms), maxbel, and certified
bounds (numbers printed by the independent checker supplement/certified-solver/check_cert.py):
  u_lb/u_ub  Zhang-Shell min(F) under union semantics
  l_lb/l_ub  min deterministic filter that outputs the room when the belief is a singleton
             and '?' otherwise (exact output on every history; don't-cares off L(F))
"""
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ALGO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver")
LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")
sys.path[:0] = [HERE, ALGO, LIB]
from filters import Filter  # noqa: E402
import regions  # noqa: E402
import sensing  # noqa: E402


def beliefs(F, cap=500000):
    Ys = sorted(F.Y, key=repr)
    succ = {(v, y): F.succ(v, y) for v in F.V for y in Ys}
    S0 = frozenset(F.V0)
    idx = {S0: 0}
    L = [S0]
    delta = []
    i = 0
    while i < len(L):
        S = L[i]
        row = []
        for y in Ys:
            T = frozenset(w for v in S for w in succ[(v, y)])
            if not T:
                row.append(-1)
                continue
            if T not in idx:
                idx[T] = len(L)
                L.append(T)
                if len(L) > cap:
                    raise MemoryError("belief cap")
            row.append(idx[T])
        delta.append(row)
        i += 1
    return L, delta, Ys


def det_filter(L, delta, Ys, label):
    tr = [(i, Ys[a], t) for i, row in enumerate(delta) for a, t in enumerate(row) if t >= 0]
    col = {i: {label(L[i])} for i in range(len(L))}
    C = sorted({o for s in col.values() for o in s})
    return Filter.from_transitions(tr, [0], col, states=list(range(len(L))), observations=Ys,
                                   colour_set=C)


def certified(F, outdir, tl):
    from gen_cert import certify
    t0 = time.perf_counter()
    info = certify(F, outdir, tl)
    m = re.search(r"CERTIFIED\s+(\d+) <= min\(F\) <= (\d+|inf)", str(info.get("checker", "")))
    lb, ub = (int(m.group(1)), (None if m.group(2) == "inf" else int(m.group(2)))) if m else (None, None)
    return dict(lb=lb, ub=ub, slb=info.get("lb"), sub=info.get("ub"), t=round(time.perf_counter() - t0, 2),
                cert_bytes=info.get("cert_bytes"))


def load(spec):
    if spec["src"] == "ipa":
        g, _ = regions.load_ipa(spec["map"])
    elif spec["src"] == "he":
        g, _ = regions.load_houseexpo(spec["map"])
    elif spec["src"] == "graph":
        g = json.load(open(spec["map"]))
    else:
        raise ValueError(spec["src"])
    return g


def analyse(spec, outdir, tl, flags):
    g = spec.get("_g") or load(spec)
    F = sensing.build_filter(g, spec["sens"], spec.get("task", "room"), spec.get("seed", 0))
    res = dict(spec={k: v for k, v in spec.items() if k != "_g"}, n=len(F.V), nd=len(g["doors"]),
               Y=len(F.Y), C=len(F.C))
    t0 = time.perf_counter()
    try:
        L, delta, Ys = beliefs(F)
    except MemoryError:
        res["reach"] = ">cap"
        return res
    res["reach"] = len(L)
    res["maxbel"] = max(len(S) for S in L)
    res["nsing"] = sum(1 for S in L if len(S) == 1)
    res["t_det"] = round(time.perf_counter() - t0, 3)
    if "u" in flags:
        r = certified(F, os.path.join(outdir, "u"), tl)
        res.update({"u_" + k: v for k, v in r.items()})
    if "l" in flags:
        colmap = {v: next(iter(F.c[v])) for v in F.V}
        D = det_filter(L, delta, Ys, lambda S: colmap[next(iter(S))] if len(S) == 1 else "?")
        r = certified(D, os.path.join(outdir, "l"), tl)
        res.update({"l_" + k: v for k, v in r.items()})
    if "/runs/he" in outdir:      # many small instances: keep verdicts only, drop certificates
        import shutil
        shutil.rmtree(outdir, ignore_errors=True)
    return res


if __name__ == "__main__":
    spec = json.loads(sys.argv[2])
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 30.0
    flags = sys.argv[4] if len(sys.argv) > 4 else "ul"
    print(json.dumps(analyse(spec, sys.argv[1], tl, flags), default=str), flush=True)
