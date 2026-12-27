"""Evidence for Lemma 7 (bisimulation quotient preserves L and C(F,s)) and Proposition 8
(min(W (x) N) = min(W) for total nuisance N), using the repository's independent tools.
    python3 test_reduce.py"""
import random
import sys
from collections import deque
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"), os.path.join(os.path.dirname(os.path.abspath(__file__)), ".")]
from filters import random_filter, sort_key
from minimize import sat_min_det
from reduce import bisim_quotient
from instances import nuisance


def same_semantics(F1, F2):
    """product of the two subset constructions: equal emptiness and equal C on all strings."""
    Ys = sorted(set(F1.Y) | set(F2.Y), key=sort_key)
    start = (frozenset(F1.V0), frozenset(F2.V0))
    seen, queue = {start}, deque([start])
    while queue:
        S1, S2 = queue.popleft()
        if bool(S1) != bool(S2) or F1.outputs_of(S1) != F2.outputs_of(S2):
            return False
        if not S1:
            continue
        for y in Ys:
            nxt = (F1.post(S1, y), F2.post(S2, y))
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return True


bad = cnt = shrunk = 0
for i in range(400):
    rng = random.Random(i)
    F = random_filter(rng.randint(3, 14), ("a", "b"), ("r", "g"), p_edge=rng.choice([.3, .6]),
                      p_branch=rng.choice([.2, .5]), n_initial=rng.randint(1, 3),
                      p_multi=rng.choice([0, .3]), max_colours=2, rng=rng)
    G, _ = bisim_quotient(F)
    cnt += 1
    shrunk += G.n < F.n
    if not same_semantics(F, G):
        bad += 1
        print("Lemma 7 FAILS on seed", i)
print(f"Lemma 7: {cnt} random filters, {shrunk} strictly reduced, {bad} semantic mismatches")

bad = cnt = 0
for i in range(60):
    rng = random.Random(1000 + i)
    W = random_filter(rng.randint(3, 7), ("a", "b"), ("r", "g", "b"), p_edge=.6, p_branch=.3,
                      n_initial=rng.randint(1, 2), p_multi=.3, max_colours=2, rng=rng)
    if not W.V0:
        continue
    F = nuisance(W, rng.randint(2, 4), i, 0.4, 0.0)
    a = sat_min_det(W, time_limit=30)
    b = sat_min_det(F, time_limit=30)
    if not (a.optimal and b.optimal):
        continue
    cnt += 1
    if a.size != b.size:
        bad += 1
        print("Prop 8 FAILS", i, a.size, b.size)
    G, _ = bisim_quotient(F)
    if not same_semantics(F, G):
        bad += 1
        print("Lemma 7 FAILS on product", i)
print(f"Prop 8: {cnt} products W(x)N with raw det-SAT minima, {bad} mismatches")
