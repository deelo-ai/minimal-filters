"""Tests of the exact minimisers (SAT, backtracking, brute force) and of the paper's claims."""
import json
import os
import random

import pytest

from filters import Filter, determinize, output_simulates, random_filter, strings_upto
from gadgets import (NFA, construction13, construction13_formulas, fig1_two_agents, fig2_filter,
                     fig3a_filter, fig3b_filter, lemma8_filter, primes, theorem11_filter,
                     FilterBuilder)
from minimize import (BudgetExceeded, backtrack_min_det, brute_force_min_det, decide,
                      greedy_merge_upper_bound, incompatibility, index_determinized, max_clique,
                      min_det, moore_minimal_size, moore_upper_bound, sat_min_det,
                      unconstrained_states)

pysat = pytest.importorskip("pysat")

DATA = os.path.join(os.path.dirname(__file__), "data", "gap_instances.json")


def check_witness(res, F):
    W = res.witness
    assert W.is_deterministic()
    assert W.n == res.size
    assert output_simulates(W, F)


# ---------------------------------------------------------------- the paper's examples

@pytest.mark.parametrize("r", [1, 2, 3, 4])
def test_construction13_prime_cycles(r):
    """Lemma 14: the deterministic minimiser has z = 1 + P(r) + p_r states."""
    F = construction13(r)
    f = construction13_formulas(r)
    assert F.n == f["n"] == 2 * f["S"] + 1
    D = determinize(F)
    assert D.n == f["det"] == 1 + f["P"] + f["S"]          # power set: children NOT merged
    res = min_det(F)
    assert res.optimal and res.size == f["z"] == 1 + f["P"] + f["p_r"]
    check_witness(res, F)
    whites = [v for v in res.witness.V if res.witness.c[v] == {"white"}]
    assert len(whites) == f["P"]                            # a single a-cycle of length P(r)


@pytest.mark.parametrize("r", [1, 2, 3])
def test_construction13_forced_sat_and_backtracking(r):
    F = construction13(r)
    z = construction13_formulas(r)["z"]
    res = sat_min_det(F, strategy="ascend", shortcut=False)
    assert res.size == z and res.log[-1][1] == "SAT"
    check_witness(res, F)
    if r <= 2:
        assert backtrack_min_det(F).size == z
        res2 = sat_min_det(F, strategy="ascend", shortcut=False, use_clique=False)
        assert res2.size == z and [e[1] for e in res2.log].count("UNSAT") == z - 1


def test_construction13_numbers_quoted_in_proof():
    # "n = r^2 ln r + 1 < r^3 when 1 < r": with the exact n = 2 S(r) + 1 this fails at r = 2
    f2 = construction13_formulas(2)
    assert f2["n"] == 11 and 11 > 2 ** 3
    for r in range(3, 40):
        assert construction13_formulas(r)["n"] < r ** 3
    assert primes(6) == [2, 3, 5, 7, 11, 13]


def test_fig1_two_agents():
    F = fig1_two_agents()                                   # V0 = {01, 10} as in Fig. 1c/1d
    assert F.n == 9
    D = determinize(F)
    assert D.n == 6
    assert {frozenset(S) for S in D.V} == {frozenset(x) for x in
                                           [{"01", "10"}, {"00", "11"}, {"12", "21"},
                                            {"11", "22"}, {"02", "20"}, {"00", "22"}]}
    res = min_det(F)
    assert res.size == 4 and res.optimal
    check_witness(res, F)
    reds = [v for v in res.witness.V if res.witness.c[v] == {"red"}]
    assert len(reds) == 1                                    # the three red states merge
    # with only '01' initial (as drawn in Fig. 1b) the power set is larger, minimum still 4
    G = fig1_two_agents(("01",))
    assert determinize(G).n == 12 and min_det(G).size == 4


def test_fig2_dramatic_compression():
    F = fig2_filter()
    assert F.n == 5 and determinize(F).n == 16
    res = min_det(F)
    assert res.size == 1
    check_witness(res, F)
    assert res.witness.c[0] == {"yellow"}
    for m in (2, 3, 6):
        G = fig2_filter(m)
        assert determinize(G).n == 2 ** m and min_det(G).size == 1


def test_fig3():
    A, B = fig3a_filter(), fig3b_filter()
    assert A.n == 19 and A.is_deterministic()
    assert B.n == 13 and not B.is_deterministic()
    assert output_simulates(B, A) and output_simulates(A, B)  # 3b is a nondet. minimiser of 3a
    ra, rb = min_det(A), min_det(B)
    assert ra.size == 14 and rb.size == 14                     # "one more state" than 13
    check_witness(ra, A)
    check_witness(rb, B)
    assert determinize(B).n == 19


# ---------------------------------------------------------------- cross-checks

def gap_instances():
    with open(DATA) as fh:
        return json.load(fh)


@pytest.mark.parametrize("case", range(14))
def test_gap_instances_all_methods_agree(case):
    """Instances whose clique bound is NOT tight (SAT must prove UNSAT)."""
    item = gap_instances()[case]
    F = Filter.from_dict(item["filter"])
    expect = item["min"]
    assert item["clique_lb"] < expect
    results = [
        sat_min_det(F),
        sat_min_det(F, strategy="descend", shortcut=False),
        sat_min_det(F, strategy="ascend", shortcut=False),
        sat_min_det(F, strategy="ascend", symmetry="bfs", shortcut=False),
        sat_min_det(F, strategy="ascend", use_clique=False, shortcut=False, reduce=False, amo=False),
        sat_min_det(F, solver="glucose4"),
    ]
    for r in results:
        assert r.optimal and r.size == expect
        check_witness(r, F)
    assert backtrack_min_det(F).size == expect
    bf = brute_force_min_det(F, k_max=3)
    assert (bf.size == expect) if expect <= 3 else bf is None
    # determinise-then-minimise gives the same answer
    assert min_det(determinize(F)).size == expect
    # PFDM-DEC at the threshold
    yes, W = decide(F, expect)
    assert yes and output_simulates(W, F) and W.n <= expect
    no, W2 = decide(F, expect - 1)
    assert no is False and W2 is None


def random_instance(rng):
    n = rng.randint(1, 5)
    return random_filter(n, ("a", "b"), ("r", "g", "b", "y")[: rng.choice([2, 3, 4])],
                         p_edge=0.3 + rng.random() * 0.6, p_branch=0.4, n_initial=rng.randint(1, 2),
                         p_multi=rng.random() * 0.5, max_colours=2,
                         deterministic=rng.random() < 0.3, rng=rng)


@pytest.mark.parametrize("seed", range(8))
def test_random_sat_vs_brute_force_vs_backtracking(seed):
    rng = random.Random(seed)
    for _ in range(25):
        F = random_instance(rng)
        r = sat_min_det(F, time_limit=30)
        assert r.optimal
        check_witness(r, F)
        assert r.lower_bound <= r.size <= r.upper_bound <= max(1, r.det_size)
        r2 = sat_min_det(F, strategy="ascend", shortcut=False, symmetry="bfs", time_limit=30)
        assert r2.size == r.size
        try:
            assert backtrack_min_det(F, node_limit=100000).size == r.size
        except BudgetExceeded as e:
            assert e.proven_lb <= r.size
        bf = brute_force_min_det(F, k_max=3)
        if bf is None:
            assert r.size > 3
        else:
            assert bf.size == r.size
            check_witness(bf, F)


@pytest.mark.parametrize("seed", range(6))
def test_det_then_min_and_lazy_backtracking(seed):
    """(c) min over F == min over determinize(F); backtracking works on F lazily."""
    rng = random.Random(100 + seed)
    for _ in range(10):
        F = random_instance(rng)
        a = min_det(F).size
        b = min_det(determinize(F)).size
        c = backtrack_min_det(F, node_limit=200000).size
        assert a == b == c


@pytest.mark.parametrize("seed", range(5))
def test_complete_single_output_inputs_reduce_to_moore_minimisation(seed):
    """With a complete deterministic single-output input every string is in L_I and its
    output is forced, so the minimum is the Moore (Myhill-Nerode) minimum."""
    rng = random.Random(200 + seed)
    for _ in range(10):
        n = rng.randint(1, 8)
        Ys = ("a", "b")
        trans = [(u, y, rng.randrange(n)) for u in range(n) for y in Ys]
        cols = {u: rng.choice(["r", "g", "b"]) for u in range(n)}
        F = Filter.from_transitions(trans, [0], cols, states=range(n)).trim()
        assert F.is_complete()
        assert min_det(F).size == moore_minimal_size(F)


def test_incompatibility_is_exact_pairwise():
    """Pairs marked incompatible have a common string with disjoint colours, others don't."""
    rng = random.Random(9)
    for _ in range(30):
        F = random_instance(rng)
        idx = index_determinized(F)
        adj = incompatibility(idx)
        for d1 in range(idx.n):
            for d2 in range(d1 + 1, idx.n):
                # BFS over pairs of D-states
                seen, stack, bad = {(d1, d2)}, [(d1, d2)], False
                while stack:
                    u, v = stack.pop()
                    if idx.out[u] & idx.out[v] == 0:
                        bad = True
                        break
                    for a in range(len(idx.symbols)):
                        e, f = idx.delta[u][a], idx.delta[v][a]
                        if e >= 0 and f >= 0 and (e, f) not in seen:
                            seen.add((e, f))
                            stack.append((e, f))
                assert bad == bool((adj[d1] >> d2) & 1)
        cl, proven = max_clique(adj)
        assert all((adj[u] >> v) & 1 for i, u in enumerate(cl) for v in cl[i + 1:])


def test_upper_bounds_are_valid():
    rng = random.Random(5)
    for _ in range(40):
        F = random_instance(rng)
        idx = index_determinized(F)
        for W in (moore_upper_bound(idx), greedy_merge_upper_bound(idx)):
            assert W.is_deterministic() and output_simulates(W, F)


# ---------------------------------------------------------------- reductions of the paper

def nfa(states, init, delta, acc, alphabet=("0", "1")):
    return NFA(set(states), set(init), set(alphabet), {k: set(v) for k, v in delta.items()}, set(acc))


def test_lemma8_reduction_from_nfa_universality():
    universal = nfa([0, 1], [0], {(0, "0"): [0, 1], (0, "1"): [0, 1], (1, "0"): [1]}, [0])
    not_univ = nfa([0, 1], [0], {(0, "0"): [1], (1, "1"): [0], (1, "0"): [1]}, [1])
    odd_ones = nfa([0, 1], [0], {(0, "1"): [1], (1, "1"): [0], (0, "0"): [0], (1, "0"): [1]}, [1])
    for A, univ in [(universal, True), (not_univ, False), (odd_ones, False)]:
        assert A.is_universal() == univ
        F = lemma8_filter(A)
        res = min_det(F)
        assert res.size == (1 if univ else 2)
        check_witness(res, F)
        assert decide(F, 1)[0] == univ


def union_nfa(dfas):
    states, init, delta, acc = set(), set(), {}, set()
    for i, D in enumerate(dfas):
        states |= {(i, q) for q in D.states}
        init |= {(i, q) for q in D.initial}
        acc |= {(i, q) for q in D.accepting}
        for (q, a), ts in D.delta.items():
            delta[((i, q), a)] = {(i, t) for t in ts}
    return NFA(states, init, {"0", "1"}, delta, acc)


def test_theorem11_reduction_from_dfa_union_universality():
    even = nfa([0, 1], [0], {(0, "1"): [1], (1, "1"): [0], (0, "0"): [0], (1, "0"): [1]}, [0])
    odd = nfa([0, 1], [0], {(0, "1"): [1], (1, "1"): [0], (0, "0"): [0], (1, "0"): [1]}, [1])
    starts1 = nfa([0, 1], [0], {(0, "1"): [1], (1, "0"): [1], (1, "1"): [1]}, [1])      # partial
    eps_or_starts0 = nfa([0, 1], [0], {(0, "0"): [1], (1, "0"): [1], (1, "1"): [1]}, [0, 1])  # partial
    cases = [([even, odd], True), ([even], False), ([odd, starts1], False),
             ([starts1, eps_or_starts0], True), ([starts1], False)]
    for dfas, univ in cases:
        assert union_nfa(dfas).is_universal() == univ
        F = theorem11_filter(dfas)
        res = min_det(F)
        assert (res.size == 1) == univ
        check_witness(res, F)


def test_theorem11_needs_a_reachable_goal_state():
    """The construction adds the z-state below 'one goal state'; if no accepting state is
    reachable the union is empty (not universal) yet the filter would have a 1-state
    (red) minimiser -- so the proof implicitly needs a reachable goal state."""
    dead = nfa([0, 1], [0], {(0, "0"): [0], (0, "1"): [0]}, [1])     # accepting state unreachable
    with pytest.raises(ValueError):
        theorem11_filter([dead])
    b = FilterBuilder()
    b.state(0, "red", initial=True)
    b.loop(0, ["0", "1"])
    F = b.build()                                                   # what remains after trimming
    assert min_det(F).size == 1


# ---------------------------------------------------------------- special cases

def test_empty_language_and_trivial_cases():
    F = Filter(V={0}, V0=set(), Y={"a"}, tau={(0, 0): {"a"}}, C={"r"}, c={0: {"r"}})
    res = min_det(F)
    assert res.size == 1 and output_simulates(res.witness, F)
    G = Filter.from_transitions([], [0], {0: {"r", "g"}})
    assert min_det(G).size == 1
    assert backtrack_min_det(F).size == 1 and brute_force_min_det(G).size == 1


def test_unconstrained_states_are_removed_soundly():
    # a nondeterministic branch that jumps to a wildcard sink (all colours, all loops)
    b = FilterBuilder()
    s = b.state("s", "r", initial=True)
    t = b.state("t", "g")
    w = b.wildcard("W")
    b.edge(s, "a", t)
    b.edge(t, "a", s)
    b.edge(s, "b", w)
    b.edge(t, "b", s)
    b.edge(t, "b", w)
    F = b.build()
    idx = index_determinized(F)
    assert len(unconstrained_states(idx)) >= 1
    r1 = sat_min_det(F, reduce=True)
    r2 = sat_min_det(F, reduce=False, shortcut=False, strategy="ascend")
    assert r1.size == r2.size == backtrack_min_det(F).size
    check_witness(r1, F)
    assert r1.removed >= 1


def test_time_limit_returns_valid_bounds():
    rng = random.Random(42)
    F = random_filter(7, ("a", "b"), ("r", "g", "b", "y"), p_edge=0.7, p_branch=0.6, n_initial=3,
                      p_multi=0.8, max_colours=3, rng=rng)
    res = sat_min_det(F, time_limit=0.5)
    assert output_simulates(res.witness, F) and res.witness.is_deterministic()
    assert res.proven_lb <= res.size
    if not res.optimal:
        assert "budget" in res.method
