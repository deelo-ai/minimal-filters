"""Exhaustive study of unique-undirected-beam (id) worlds on small room graphs.
python3 -I idbeam_small.py NMAX  -> for every connected simple graph on n<=NMAX rooms (up to
isomorphism) prints n, edges, #triangles, min(F_id) (exact, LazyMin) ; checks Theorem 1."""
import itertools, sys, json
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "."),
                os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver"), os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib")]
from lazymin import solve
from reduce import bisim_quotient
import sensing


def graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    perms = list(itertools.permutations(range(n)))
    seen = set()
    for mask in range(1 << len(pairs)):
        E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        # connected?
        adj = {v: set() for v in range(n)}
        for a, b in E:
            adj[a].add(b); adj[b].add(a)
        st, sn = [0], {0}
        while st:
            x = st.pop()
            for y in adj[x] - sn:
                sn.add(y); st.append(y)
        if len(sn) < n:
            continue
        can = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in perms)
        if can in seen:
            continue
        seen.add(can)
        yield list(can)


def triangles(n, E):
    S = set(map(tuple, E))
    return [t for t in itertools.combinations(range(n), 3)
            if (t[0], t[1]) in S and (t[0], t[2]) in S and (t[1], t[2]) in S]


def graph_dict(n, E):
    return dict(rooms=[dict(id=i, area_m2=10, elong=1, cat=None) for i in range(n)],
                doors=[dict(a=a, b=b, nx=1, ny=0) for a, b in E])


def minF(g, sens="id"):
    F = sensing.build_filter(g, sens, "room")
    G, _ = bisim_quotient(F)
    r = solve(G, time_limit=120)
    assert r.optimal, (g, r.lb, r.ub)
    return r.ub


if __name__ == "__main__":
    NMAX = int(sys.argv[1])
    for n in range(3, NMAX + 1):
        bad = 0
        stats = {}
        for E in graphs(n):
            t = triangles(n, E)
            m = minF(graph_dict(n, E))
            key = (len(t) > 0, m - n)
            stats[key] = stats.get(key, 0) + 1
            if not t and m != n:
                bad += 1
                print("COUNTEREXAMPLE", n, E, m)
            print(json.dumps(dict(n=n, E=E, tri=len(t), min=m)), flush=True)
        print("# n=%d  (has_triangle, min-n) -> count: %s ; triangle-free violations: %d" % (n, sorted(stats.items()), bad), flush=True)
