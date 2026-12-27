"""Chromatic-number lower bound (proof.md, Lemma 9): the F'-states of any simulator
cover I(F) by sets of pairwise compatible info states, so min(F) >= chi(G) for the
incompatibility graph G (and for every subgraph of it)."""
import time


def chromatic_lb(adj, n, clique, deadline=None, budget=200000, cmax=None, max_lits=4_000_000):
    """Largest c such that 'G is not (c-1)-colourable' was PROVEN (>= len(clique)),
    together with a flag telling whether chi(G) was determined exactly."""
    from pysat.solvers import Solver
    lb = max(1, len(clique))
    cmax = cmax or n
    c = lb
    m = sum(bin(x).count("1") for x in adj) // 2
    while c <= cmax:
        if deadline is not None and time.perf_counter() > deadline:
            return c, False
        if (m + n) * c > max_lits:      # encoding too large: stop with what is proven
            return c, False
        # is G c-colourable?
        s = Solver(name="cadical195")
        var = lambda v, j: v * c + j + 1  # noqa: E731
        for v in range(n):
            s.add_clause([var(v, j) for j in range(c)])
        for v in range(n):
            x = adj[v] >> (v + 1)
            w = v + 1
            while x:
                if x & 1:
                    for j in range(c):
                        s.add_clause([-var(v, j), -var(w, j)])
                x >>= 1
                w += 1
        for i, v in enumerate(clique[:c]):
            s.add_clause([var(v, i)])
        s.conf_budget(budget)
        r = s.solve_limited()
        s.delete()
        if r is True:
            return c, True       # chi = c (c-1 was refuted or c = clique size)
        if r is None:
            return c, False      # c-colourability unknown: proven chi >= c
        c += 1                   # not c-colourable: chi >= c+1
        if deadline is not None and time.perf_counter() > deadline:
            return c, False
    return c, False
