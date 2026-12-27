"""Exhaustive check of Theorem 2 (exact localisation-status reporter with id beams) on all connected
simple graphs with 3..NMAX rooms: min = n + 1 + strong chromatic index.  python3 -I idbeam_small_L.py 6"""
import sys, json
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "."),
                os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver"), os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")]
from idbeam_small import graphs, graph_dict
from strong_check import predict
import sensing, analyse_real
from reduce import bisim_quotient
from lazymin import solve
NMAX = int(sys.argv[1])
for n in range(3, NMAX + 1):
    bad = tot = 0
    for E in graphs(n):
        g = graph_dict(n, E)
        F = sensing.build_filter(g, "id", "room")
        L, delta, Ys = analyse_real.beliefs(F)
        col = {v: next(iter(F.c[v])) for v in F.V}
        D = analyse_real.det_filter(L, delta, Ys, lambda S: col[next(iter(S))] if len(S) == 1 else "?")
        G, _ = bisim_quotient(D)
        r = solve(G, time_limit=120)
        assert r.optimal
        p, cs = predict(g)
        tot += 1
        if p != r.ub:
            bad += 1
            print("MISMATCH", n, E, r.ub, p)
        print(json.dumps(dict(n=n, E=E, L=r.ub, strong=cs, reach=len(L))), flush=True)
    print(f"# n={n}: {tot} graphs, {bad} mismatches", flush=True)
