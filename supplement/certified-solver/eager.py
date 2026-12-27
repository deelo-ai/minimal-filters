"""EAGER: a strong determinise-then-SAT baseline (added in the deepening round).

It is deliberately given every cheap tool LazyMin has, so that a comparison with
LazyMin isolates *laziness* (sampling the determinisation) and nothing else:

  0. (caller) the same bisimulation pre-quotient;
  1. a k=1 pre-check by the exact antichain verifier, one candidate per colour
     (no determinisation needed; settles min = 1);
  2. full determinisation (bitmask post-images, memory cap on #info states);
  3. removal of unconstrained info states (proof.md Lemma 6), Moore upper bound;
  4. clique + chromatic lower bounds on the incompatibility graph (full graph if it has
     <= 3000 constrained info states, else on the first 3000 in BFS order: witnesses
     internal to the subset, hence sound);
  5. ascending SAT on the SAME relational CNF P_k(T) with T = all constrained info states
     (Relaxation of lazymin.py, clique symmetry breaking when a clique is known, BFS
     symmetry breaking otherwise).  With T = I(F) minus free states, every model is a
     simulator (Lemma 4 + Lemma 6); we still re-verify each witness.
"""
import time
from lazymin import (BitFilter, InfoRegistry, Relaxation, verify_antichain_reg, VerifyTimeout,
                     unconstrained, moore_ub, incompatible_pairs, _clique_in_T, _trim_dfa, Result)


def eager(G, time_limit=60.0, max_info=1_500_000, clique_limit=3000, kcap=150):
    t0 = time.perf_counter()
    dl = t0 + time_limit
    bf = BitFilter(G)
    reg = InfoRegistry(bf)
    stats = {}
    # 1. k = 1 pre-check
    for o in range(bf.NC):
        try:
            cex, _ = verify_antichain_reg(reg, [[0] * bf.A], [o], 1, deadline=dl)
        except VerifyTimeout:
            return Result(min=None, lb=1, ub=None, stage="k1-timeout", seconds=time.perf_counter() - t0)
        if not cex:
            return Result(min=1, lb=1, ub=1, witness=([[0] * bf.A], [o]), stage="k1",
                          discovered=len(reg.sets), seconds=time.perf_counter() - t0)
    lb = 2  # k = 1 refuted by the exact verifier for every colour
    # 2. full determinisation
    i = 0
    while i < len(reg.sets):
        if len(reg.sets) > max_info:
            return Result(min=None, lb=lb, ub=None, stage="det-memcap", discovered=len(reg.sets),
                          seconds=time.perf_counter() - t0)
        if (i & 1023) == 0 and time.perf_counter() > dl:
            return Result(min=None, lb=lb, ub=None, stage="det-timeout", discovered=len(reg.sets),
                          seconds=time.perf_counter() - t0)
        reg.succ(i)
        i += 1
    n = len(reg.sets)
    stats["det"] = n
    free = unconstrained(reg, (1 << bf.NC) - 1)
    W = moore_ub(reg, bf.A, bf.NC)
    ub, best = len(W[0]), W
    cons = [j for j in range(n) if not free[j]]
    # 4. clique / chromatic lower bound
    sub = cons if len(cons) <= clique_limit else cons[:clique_limit]
    cl = []
    if time.perf_counter() < dl:
        cl, adj = _clique_in_T(reg, sub, set(sub))
        lb = max(lb, len(cl))
        if time.perf_counter() < dl and lb < ub:
            from chromatic import chromatic_lb
            pos = {x: j for j, x in enumerate(sub)}
            cdl = time.perf_counter() + 0.15 * (dl - time.perf_counter())
            chi, _ = chromatic_lb(adj, len(sub), [pos[x] for x in cl], cdl, budget=50000,
                                  cmax=ub - 1)
            lb = max(lb, chi)
    stats["clique"] = len(cl)
    # 5. ascending SAT on P_k(all constrained info states)
    consset = set(cons)
    while lb < ub and lb <= kcap and time.perf_counter() < dl:
        k = lb
        enc = Relaxation(k, bf.A, bf.NC, "cadical195", clique=cl if cl else None)
        for s in cons:
            enc.add_state(s, reg.cmask[s], s == 0)
        for s in cons:
            for a, t in enumerate(reg.delta[s]):
                if t >= 0 and t in consset:
                    enc.add_edge(s, a, t)
        for x in range(len(cl)):
            for y in range(x + 1, len(cl)):
                enc.add_incompatible(cl[x], cl[y])
        r = enc.solve(deadline=dl)
        if r is None:
            enc.close()
            break
        if r is False:
            lb = k + 1
            enc.close()
            continue
        delta, out = enc.model_dfa()
        enc.close()
        try:
            cex, _ = verify_antichain_reg(reg, delta, out, 1, deadline=dl + 30)
        except VerifyTimeout:
            cex = None
            stats["unverified_witness"] = True
        if cex:
            raise AssertionError("eager: model of the full CNF is not a simulator (bug)")
        W = _trim_dfa(delta, out)
        ub, best = len(W[0]), W
    opt = lb >= ub
    return Result(min=ub if opt else None, lb=min(lb, ub), ub=ub, witness=best, stage="sat",
                  discovered=n, seconds=time.perf_counter() - t0, **stats)
