"""Shared helpers for the experiment scripts in supplement/ (see supplement/lib/README.md).

Two exact methods are compared throughout:

  (a) det+SAT   ``minimize.sat_min_det``: build det(F) (subset construction), compute
                the clique (fooling-set) lower bound and a heuristic upper bound, and
                close the gap with incremental SAT.  The time includes determinization.
  (b) backtrack the exhaustive backtracking search ``minimize._bt_search`` (code/minimize.py), run for
                k = 1, 2, ... until a deterministic simulator with k states exists.  It
                never builds det(F): reached sets are produced lazily, only for the
                (reached set, candidate state) pairs that the partial candidate reaches.

Both report a PROVEN minimum or give up within a budget.  Every witness is re-checked
with ``filters.output_simulates`` outside the timed region.

Structural analysis of det(F) (``analyse``) reports the quantities used in
research/significance.md: |det F|, the exact maximum fooling set omega (maximum clique of
the incompatibility graph, proven by branch and bound), whether F is string
single-output (SSO), and, for SSO inputs, whether det(F) lies in the efficient classes
of Zhang & Shell (ICRA 2023): compatibility equivalence (NC), globally language
comparable (GLC), chordal compatibility graph, comparable zip candidates (CZC).
"""
from __future__ import annotations

import csv
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = HERE  # the shared modules sit next to this file in supplement/lib/
FIGS = os.path.join(HERE, "figs")  # output folder of the plotting helpers (not used by the supplement)
sys.path.insert(0, CODE)

from filters import Filter, output_simulates  # noqa: E402
from gadgets import FilterBuilder  # noqa: E402
from minimize import (_Budget, _bt_search, incompatibility, index_determinized,  # noqa: E402
                      max_clique, sat_min_det)


# ---------------------------------------------------------------------------
# bit helpers
# ---------------------------------------------------------------------------

def popcount(x: int) -> int:
    return bin(x).count("1")


def bits(x: int):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


# ---------------------------------------------------------------------------
# graph properties of the compatibility graph of det(F)
# ---------------------------------------------------------------------------

def is_chordal(nbr: list) -> bool:
    """Maximum cardinality search + perfect-elimination test (Tarjan & Yannakakis 1984).
    ``nbr[v]`` is the bitmask of the (open) neighbourhood of v."""
    n = len(nbr)
    weight = [0] * n
    done = 0
    order = []
    for _ in range(n):
        best, bw = -1, -1
        for v in range(n):
            if not (done >> v) & 1 and weight[v] > bw:
                best, bw = v, weight[v]
        order.append(best)
        done |= 1 << best
        for u in bits(nbr[best] & ~done):
            weight[u] += 1
    pos = [0] * n
    for i, v in enumerate(order):
        pos[v] = i
    for v in order:
        earlier = [u for u in bits(nbr[v]) if pos[u] < pos[v]]
        if len(earlier) <= 1:
            continue
        f = max(earlier, key=lambda x: pos[x])
        rest = 0
        for u in earlier:
            if u != f:
                rest |= 1 << u
        if rest & ~nbr[f]:
            return False
    return True


def language_inclusion(idx) -> list:
    """incl[d] = bitmask of e with L(d) subset of L(e) (extensions from D-states);
    greatest fixpoint of: defined(d) within defined(e) and successors included."""
    n, A = idx.n, len(idx.symbols)
    dfn = [sum(1 << a for a in range(A) if idx.delta[d][a] >= 0) for d in range(n)]
    incl = [[(dfn[d] & ~dfn[e]) == 0 for e in range(n)] for d in range(n)]
    changed = True
    while changed:
        changed = False
        for d in range(n):
            row = incl[d]
            for e in range(n):
                if row[e]:
                    for a in range(A):
                        x = idx.delta[d][a]
                        if x >= 0 and not incl[x][idx.delta[e][a]]:
                            row[e] = False
                            changed = True
                            break
    return [sum(1 << e for e in range(n) if incl[d][e]) for d in range(n)]


def analyse(F: Filter, clique_nodes: int = 200_000, classes: bool = True, class_limit: int = 700) -> dict:
    """Structural data on det(F).  Class flags are computed for SSO inputs with
    |det F| <= class_limit (otherwise reported as None)."""
    t0 = time.perf_counter()
    idx = index_determinized(F)
    t_det = time.perf_counter() - t0
    N = idx.n
    res = dict(det_size=N, det_seconds=t_det, width=max((len(S) for S in idx.states), default=0))
    if N == 0:
        res.update(omega=1, omega_proven=True, sso=True, nc=None, glc=None, chordal=None, czc=None, nme=None)
        return res
    adj = incompatibility(idx)
    cl, proven = max_clique(adj, clique_nodes)
    res.update(omega=max(1, len(cl)), omega_proven=proven)
    sso = all(popcount(o) == 1 for o in idx.out)
    res["sso"] = sso
    res.update(nc=None, glc=None, chordal=None, czc=None, nme=None)
    if not (classes and sso and N <= class_limit):
        return res
    full = (1 << N) - 1
    comp = [(full & ~adj[d]) & ~(1 << d) for d in range(N)]          # open neighbourhoods
    closed = [comp[d] | (1 << d) for d in range(N)]
    res["nc"] = all(closed[e] == closed[d] for d in range(N) for e in bits(comp[d]))
    res["chordal"] = is_chordal(comp)
    A = len(idx.symbols)
    czc = True
    for d in range(N):
        if not czc:
            break
        for e in bits(comp[d]):
            if e < d:
                continue
            for a in range(A):
                x, z = idx.delta[d][a], idx.delta[e][a]
                if x >= 0 and z >= 0 and x != z:
                    cx, cz = closed[x], closed[z]
                    if (cx & ~cz) and (cz & ~cx):
                        czc = False
                        break
            if not czc:
                break
    res["czc"] = czc
    incl = language_inclusion(idx)
    res["glc"] = all(((incl[d] >> e) & 1) or ((incl[e] >> d) & 1)
                     for d in range(N) for e in bits(comp[d]))
    res["nme"] = all(idx.delta[d][a] >= 0 for d in range(N) for a in range(A))
    return res


# ---------------------------------------------------------------------------
# the two exact methods
# ---------------------------------------------------------------------------

class HardTimeout(Exception):
    pass


def _alarm(signum, frame):
    raise HardTimeout()


def _with_cap(fn, cap):
    """Run fn() under a hard wall-clock cap (SIGALRM; worker processes on Linux)."""
    import signal
    old = signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, cap)
    try:
        return fn()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


def capped_call(fn, cap: float):
    """Run fn() in a forked child and SIGKILL it after ``cap`` seconds; returns fn()'s
    (picklable) result, or None on timeout.  Used for the SAT solver, whose C code must
    not be interrupted by a Python signal handler."""
    import pickle
    import select
    import signal
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:  # child
        os.close(r)
        try:
            res = ("ok", fn())
        except BaseException as e:  # noqa: BLE001
            res = ("err", repr(e))
        data = pickle.dumps(res)
        with os.fdopen(w, "wb") as fh:
            fh.write(data)
        os._exit(0)
    os.close(w)
    t0 = time.perf_counter()
    chunks = []
    timed_out = False
    with os.fdopen(r, "rb", buffering=0) as fh:
        fd = fh.fileno()
        while True:
            remaining = cap - (time.perf_counter() - t0)
            if remaining <= 0:
                timed_out = True
                break
            ready, _, _ = select.select([fd], [], [], remaining)
            if not ready:
                timed_out = True
                break
            chunk = os.read(fd, 1 << 16)
            if not chunk:
                break
            chunks.append(chunk)
    if timed_out:
        os.kill(pid, signal.SIGKILL)
    os.waitpid(pid, 0)
    if timed_out:
        return None
    status, val = pickle.loads(b"".join(chunks))
    if status == "err":
        raise RuntimeError(val)
    return val


def solve_detsat(F: Filter, cap: float, use_clique: bool = True) -> dict:
    """(a) determinize + clique bound + SAT, with a hard wall-clock cap (the solver runs
    in a forked child that is killed at the cap).  ``sat_min`` is None if the minimum
    was not proven within the cap."""
    def job():
        t0 = time.perf_counter()
        r = sat_min_det(F, time_limit=0.8 * cap, verify=False, chunk_conflicts=2000,
                        descend_conflicts=10000, use_clique=use_clique)
        dt = time.perf_counter() - t0
        return dict(sat_min=r.size if r.optimal else None, sat_ub=r.size, sat_lb=r.proven_lb,
                    sat_seconds=dt, clique_lb=r.lower_bound, heuristic_ub=r.upper_bound,
                    sat_calls=len(r.log), bounds_only=(len(r.log) == 0 and r.optimal),
                    sat_method=r.method, ok=output_simulates(r.witness, F))
    t0 = time.perf_counter()
    res = capped_call(job, cap + 2.0)
    if res is None or res["sat_seconds"] > cap:
        return dict(sat_min=None, sat_ub=None if res is None else res["sat_ub"],
                    sat_lb=None if res is None else res["sat_lb"],
                    sat_seconds=cap if res is None else res["sat_seconds"],
                    clique_lb=None if res is None else res["clique_lb"],
                    heuristic_ub=None if res is None else res["heuristic_ub"], sat_calls=None,
                    bounds_only=False, sat_method="cap exceeded")
    if not res.pop("ok"):
        raise AssertionError("det+SAT witness does not simulate F")
    return res


def solve_backtrack(F: Filter, node_limit: int, cap: float) -> dict:
    """(b) backtracking over k = 1, 2, ... without determinization, with a hard
    wall-clock cap and a node limit per value of k.  ``bt_lb`` is the proven bound
    (every k' < bt_lb was refuted exhaustively)."""
    t0 = time.perf_counter()
    if not F.V0:
        return dict(bt_min=1, bt_lb=1, bt_seconds=0.0)
    state = {"k": 1}

    def search():
        while True:
            try:
                W = _bt_search(F, state["k"], node_limit)
            except _Budget:
                return None
            if W is not None:
                return W
            state["k"] += 1

    try:
        W = _with_cap(search, cap)
    except HardTimeout:
        W = None
    dt = time.perf_counter() - t0
    if W is None:
        return dict(bt_min=None, bt_lb=state["k"], bt_seconds=dt)
    if W.n != state["k"] or not output_simulates(W, F):
        raise AssertionError("backtracking witness invalid")
    return dict(bt_min=state["k"], bt_lb=state["k"], bt_seconds=dt)


# ---------------------------------------------------------------------------
# instance families that are not in the lab
# ---------------------------------------------------------------------------

def shift_register_filter(m: int) -> Filter:
    """SSO filter with 2m+3 states whose minimal deterministic simulator needs at least
    2^m states: vertex 0 loops on {0,1}; reading bit a enters (1,a); (i,a) -> (i+1,a) on
    either bit (i < m); query sigma_i sends (i,a) to the sink o_a (colour b_a).  All other
    vertices have colour g.  The reached set after s (|s| >= m) records the last m bits."""
    b = FilterBuilder(observations=["0", "1"] + [f"q{i}" for i in range(1, m + 1)])
    z = b.state("0", "g", initial=True)
    b.loop(z, ["0", "1"])
    o = {a: b.state(f"o{a}", f"b{a}") for a in "01"}
    cells = {(i, a): b.state(f"m{i}{a}", "g") for i in range(1, m + 1) for a in "01"}
    for a in "01":
        b.edge(z, a, cells[(1, a)])
        for i in range(1, m):
            b.edge(cells[(i, a)], ["0", "1"], cells[(i + 1, a)])
        for i in range(1, m + 1):
            b.edge(cells[(i, a)], f"q{i}", o[a])
    return b.build()


def sso_product_filter(rng, n_world: int, n_sensor: int, observations=("a", "b"),
                       colours=("r", "g", "b"), p_branch: float = 0.4) -> Filter:
    """A random SSO filter: the colour comes from a random complete DFA M (the world's
    output process); the language and the nondeterminism come from a random NFA N (the
    sensor model).  Vertices are the reachable pairs (q, p) of M x N, coloured by q, so
    every reached set is monochromatic."""
    from filters import random_filter
    Ys = list(observations)
    M = {(q, y): rng.randrange(n_world) for q in range(n_world) for y in Ys}
    col = {q: rng.choice(list(colours)) for q in range(n_world)}
    N = random_filter(n_sensor, Ys, ("x",), p_edge=0.6, p_branch=p_branch,
                      n_initial=rng.randint(1, 2), p_multi=0.0, rng=rng)
    b = FilterBuilder(observations=Ys)
    start = [(0, p) for p in sorted(N.V0, key=repr)]
    seen = set(start)
    stack = list(start)
    for v in start:
        b.state(v, col[v[0]], initial=True)
    while stack:
        q, p = stack.pop()
        for y in Ys:
            for p2 in N.post({p}, y):
                w = (M[(q, y)], p2)
                if w not in seen:
                    seen.add(w)
                    b.state(w, col[w[0]])
                    stack.append(w)
                b.edge((q, p), y, w)
    return b.build()


# ---------------------------------------------------------------------------
# output
# ---------------------------------------------------------------------------

def write_csv(path: str, rows: list) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    keys: list = []
    for r in rows:
        for k in r:
            if k not in keys:
                keys.append(k)
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=keys)
        w.writeheader()
        for r in rows:
            w.writerow({k: _fmt(r.get(k)) for k in keys})


def _fmt(v):
    if isinstance(v, float):
        return f"{v:.4g}"
    if v is None:
        return ""
    return v


# chart style (dataviz skill reference palette, light mode; first three slots validated
# for all-pairs use in scatter plots)
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
INK, INK2, GRID, AXIS = "#191919", "#666666", "#e7e7e7", "#c2c2c2"


def setup_matplotlib():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 9, "axes.titlesize": 9.5,
        "axes.labelsize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8, "legend.fontsize": 8,
        "axes.edgecolor": AXIS, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
        "text.color": INK, "axes.titlecolor": INK, "axes.grid": True, "grid.color": GRID,
        "grid.linewidth": 0.6, "axes.axisbelow": True, "axes.spines.top": False,
        "axes.spines.right": False, "lines.linewidth": 2.0, "lines.markersize": 5,
        "legend.frameon": False, "pdf.fonttype": 42, "savefig.bbox": "tight",
    })
    return plt
