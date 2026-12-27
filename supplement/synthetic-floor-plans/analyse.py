"""Measure one robot instance (track robot-case).

    python3 analyse.py OUTDIR 'SPEC_JSON' TIME_LIMIT

Prints one JSON line.  Quantities (all exact unless marked):
  n            regions (vertices of the derived filter F)
  doors, Y     doorways, observation symbols
  bisim        vertices after colour-respecting bisimulation quotient (sound pre-reduction)
  reach        nonempty reachable belief states of the subset construction from V0
               (= size of the naive belief tracker, which outputs any colour of C(S))
  moore        Moore-minimal partial DFA that outputs the exact set C(S) (classical
               minimisation of the belief tracker; no don't-cares used)
  exact_lb/ub  min deterministic filter that outputs the exact set C(S) on every s in L(F)
               (don't-cares outside L(F) used) -- solved by the same certified solver
  union_lb/ub  min(F): min deterministic output-simulating filter (union semantics, ZS22)
               -- certified by the independent checker of supplement/certified-solver (drat-trim)
  singleton    fraction of reachable beliefs of size 1 ; maxbel: largest reachable belief
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ALGO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../certified-solver")   # copy of repo supplement/certified-solver with drat-trim built
LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib")
sys.path[:0] = [HERE, ALGO, LIB]

from filters import Filter  # noqa: E402


def beliefs(F, cap=2_000_000):
    """BFS over the subset construction.  Returns (list of frozensets, delta dict)."""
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


def colours_of(F, S):
    out = set()
    for v in S:
        out |= set(F.c[v])
    return frozenset(out)


def moore_partial(L, delta, outs):
    """Coarsest partition of a partial DFA respecting outputs and (block-)successors,
    with 'undefined' a distinct successor value."""
    ids = {}
    block = [ids.setdefault(o, len(ids)) for o in outs]
    nb = len(ids)
    while True:
        sig = {}
        new = []
        for i in range(len(L)):
            key = (block[i],) + tuple(block[t] if t >= 0 else -1 for t in delta[i])
            new.append(sig.setdefault(key, len(sig)))
        if len(sig) == nb:
            return nb
        block, nb = new, len(sig)


def exact_output_filter(F, L, delta, Ys):
    """Deterministic filter on beliefs, colour = the exact colour set (as one label)."""
    tr = []
    for i, row in enumerate(delta):
        for a, t in enumerate(row):
            if t >= 0:
                tr.append((i, Ys[a], t))
    col = {i: {"|".join(sorted(map(str, colours_of(F, L[i]))))} for i in range(len(L))}
    C = sorted({o for s in col.values() for o in s})
    return Filter.from_transitions(tr, [0], col, states=list(range(len(L))), observations=Ys,
                                   colour_set=C)


def monitor_filter(F, L, delta, Ys, flag="in"):
    """Conservative monitor: deterministic belief filter whose single output is
    'alarm' iff `flag` is a possible colour of the belief (robot MIGHT be in the restricted
    room), else 'ok'.  Its minimum is the size of the smallest conservative alarm."""
    tr = [(i, Ys[a], t) for i, row in enumerate(delta) for a, t in enumerate(row) if t >= 0]
    col = {i: {"alarm" if flag in colours_of(F, L[i]) else "ok"} for i in range(len(L))}
    C = sorted({o for s in col.values() for o in s})
    return Filter.from_transitions(tr, [0], col, states=list(range(len(L))), observations=Ys,
                                   colour_set=C)


def certified_min(F, outdir, tl):
    from gen_cert import certify
    t0 = time.perf_counter()
    info = certify(F, outdir, tl)
    import re
    m = re.search(r"CERTIFIED\s+(\d+) <= min\(F\) <= (\d+|inf)", str(info.get("checker", "")))
    clb, cub = (int(m.group(1)), (None if m.group(2) == "inf" else int(m.group(2)))) if m else (None, None)
    return dict(clb=clb, cub=cub, lb=info.get("lb"), ub=info.get("ub"), opt=info.get("opt"),
                lb_cert=info.get("lb_certified_by_generator"), checker=info.get("checker"),
                t=round(time.perf_counter() - t0, 2), t_solve=info.get("t_solve"),
                disc=info.get("disc"), sample=info.get("T"))


def build(spec):
    import worlds
    k = spec["kind"]
    if k == "map":
        w = worlds.world(spec["name"])
    elif k == "office":
        w = worlds.office_corridor(spec["m"], spec.get("types", "o"), spec.get("cbeams", 0))
    elif k == "warehouse":
        w = worlds.warehouse(spec["aisles"], spec.get("rack", 2), spec.get("cross", True))
    elif k == "bsp":
        import bsp
        w = bsp.random_building(spec["rooms"], spec["seed"], spec.get("types", 2),
                                spec.get("loops", 0.0), spec.get("oneway", 0.0))
    elif k == "ring":
        import ringcorr
        pat = spec.get("pattern") or ringcorr.pattern_for(spec["nseg"], spec.get("pseed", 0))
        w = ringcorr.ring_world(spec["nseg"], pat, spec.get("closed", True),
                                oneway_beams=spec.get("oneway_beams", False))
    elif k == "agents":
        sys.path.insert(0, ALGO)
        from instances import ring_agents
        return ring_agents(spec["m"], spec["agents"], spec.get("task", "together"),
                           spec.get("V0", "distinct")), None
    elif k == "filter":
        import grid_crash
        if "corridor" in spec:
            spec = dict(spec, grid=grid_crash.corridor_grid(spec["corridor"], spec.get("cseed", 0),
                                                           spec.get("density", 0.3)))
        return grid_crash.build(spec), None
    else:
        raise ValueError(k)
    if "retype" in spec:
        w = worlds.retype(w, spec["retype"], spec.get("rseed", 0))
    if spec.get("oneway_frac"):
        w = worlds.make_oneway(w, spec["oneway_frac"], spec.get("oseed", 0))
    return w.filter(spec.get("sensing", "compass"), spec.get("task", "room"),
                    spec.get("start", "all")), w


def analyse(spec, outdir, tl, do_exact=True, do_union=True, do_mon=False):
    from reduce import bisim_quotient
    F, w = build(spec)
    res = dict(spec=spec, n=len(F.V), Y=len(F.Y), V0=len(F.V0), C=len(F.C))
    if w is not None:
        res["doors"] = len(w.doors)
    t0 = time.perf_counter()
    G, _ = bisim_quotient(F)
    res["bisim"] = len(G.V)
    try:
        res["reach_q"] = len(beliefs(G, cap=200000)[0])
    except MemoryError:
        res["reach_q"] = ">cap"
    try:
        L, delta, Ys = beliefs(F)
    except MemoryError:
        res["reach"] = ">cap"
        return res
    res["reach"] = len(L)
    res["maxbel"] = max(len(S) for S in L)
    res["singleton"] = round(sum(1 for S in L if len(S) == 1) / len(L), 3)
    outs = [colours_of(F, S) for S in L]
    res["moore"] = moore_partial(L, delta, outs)
    res["t_det"] = round(time.perf_counter() - t0, 2)
    if do_exact:
        E = exact_output_filter(F, L, delta, Ys)
        r = certified_min(E, os.path.join(outdir, "exact"), tl)
        res.update({"exact_" + k: v for k, v in r.items()})
    if do_mon and spec.get("task") == "restricted":
        M = monitor_filter(F, L, delta, Ys)
        r = certified_min(M, os.path.join(outdir, "mon"), tl)
        res.update({"mon_" + k: v for k, v in r.items()})
    if do_union:
        r = certified_min(F, os.path.join(outdir, "union"), tl)
        res.update({"union_" + k: v for k, v in r.items()})
    return res


if __name__ == "__main__":
    spec = json.loads(sys.argv[2])
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 60.0
    flags = sys.argv[4] if len(sys.argv) > 4 else "eu"
    res = analyse(spec, sys.argv[1], tl, "e" in flags, "u" in flags, "m" in flags)
    print(json.dumps(res, default=str), flush=True)
