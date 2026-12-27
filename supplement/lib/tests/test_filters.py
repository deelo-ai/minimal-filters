"""Tests of the filter data type, determinisation and the exact simulation checker."""
import itertools
import random

import pytest

from filters import (Filter, determinize, output_equivalent, output_simulates,
                     random_deterministic_filter, random_filter, simulation_counterexample,
                     simulation_relation, strings_upto)


def small_nfa():
    # two initial states with different colours, a multi-colour vertex, nondeterminism
    return Filter.from_transitions(
        [(0, "a", 1), (0, "a", 2), (1, "b", 0), (2, "b", 3), (3, "a", 3), (4, "b", 2)],
        initial=[0, 4],
        colours={0: "r", 1: "g", 2: {"g", "b"}, 3: "r", 4: "b"},
    )


# ---------------------------------------------------------------- definitions

def test_validation_rejects_bad_filters():
    with pytest.raises(ValueError):  # empty output set is not allowed (c : V -> 2^C minus {})
        Filter(V={0}, V0={0}, Y={"a"}, tau={}, C={"r"}, c={0: set()})
    with pytest.raises(ValueError):  # colour outside C
        Filter(V={0}, V0={0}, Y={"a"}, tau={}, C={"r"}, c={0: {"g"}})
    with pytest.raises(ValueError):  # missing colour
        Filter(V={0, 1}, V0={0}, Y={"a"}, tau={}, C={"r"}, c={0: {"r"}})
    with pytest.raises(ValueError):  # transition to a non-state
        Filter(V={0}, V0={0}, Y={"a"}, tau={(0, 1): {"a"}}, C={"r"}, c={0: {"r"}})
    with pytest.raises(ValueError):  # observation not in Y
        Filter(V={0}, V0={0}, Y={"a"}, tau={(0, 0): {"b"}}, C={"r"}, c={0: {"r"}})
    with pytest.raises(ValueError):  # initial state not a state
        Filter(V={0}, V0={1}, Y={"a"}, tau={}, C={"r"}, c={0: {"r"}})


def test_union_semantics_reach_and_crash():
    F = small_nfa()
    assert F.reach("") == {0, 4}
    assert F.output("") == {"r", "b"}                       # union over V0
    assert F.reach("a") == {1, 2}
    assert F.output("a") == {"g", "b"}                      # union of {g} and {g,b}
    assert F.reach("b") == {2}                              # only 4 has a b-edge
    assert F.reach("ab") == {0, 3}
    assert F.output("ab") == {"r"}
    assert F.reach("aba") == {1, 2, 3}
    assert F.reach("bb") == {3} and F.in_language("bb")
    assert F.crashes("bbb") and not F.in_language("bbb") and F.output("bbb") == set()
    assert F.in_language("abaaaa")
    # prefix-closure of L_I
    for s in strings_upto(F.Y, 6):
        if F.in_language(s):
            assert all(F.in_language(s[:i]) for i in range(len(s)))


def test_determinism_predicate_matches_paper_definition():
    F = small_nfa()
    assert not F.is_deterministic()                         # two initial states
    G = Filter.from_transitions([(0, "a", 1), (1, "a", 0), (1, "b", 1)], [0], {0: "r", 1: "g"})
    assert G.is_deterministic()
    H = Filter.from_transitions([(0, "a", 1), (0, "a", 0)], [0], {0: "r", 1: "g"})
    assert not H.is_deterministic()                         # tau(0,1) and tau(0,0) share 'a'
    # several labels on one edge are fine
    K = Filter(V={0, 1}, V0={0}, Y={"a", "b"}, tau={(0, 1): {"a", "b"}}, C={"r"}, c={0: "r", 1: "r"})
    assert K.is_deterministic()


def test_trim_and_relabel():
    F = Filter.from_transitions([(0, "a", 1), (2, "a", 0)], [0], {0: "r", 1: "g", 2: "b"})
    assert not F.is_trim()
    T = F.trim()
    assert T.V == {0, 1} and T.is_trim()
    R, mp = F.relabel()
    assert mp[0] == 0 and set(R.V) == {0, 1, 2}


def test_json_roundtrip_and_canonical_form():
    rng = random.Random(3)
    for _ in range(20):
        F = random_filter(rng.randint(1, 6), rng=rng, n_initial=2)
        G = Filter.from_json(F.to_json())
        assert G.V == F.V and G.V0 == F.V0 and G.Y == F.Y and G.C == F.C
        assert G.tau == F.tau and G.c == F.c
    D = random_deterministic_filter(6, rng=rng)
    P, _ = D.relabel({v: ("x", v) for v in D.V})
    assert D.canonical_form() == P.canonical_form()


# ---------------------------------------------------------------- determinisation

@pytest.mark.parametrize("seed", range(25))
def test_determinize_preserves_language_and_outputs(seed):
    rng = random.Random(seed)
    F = random_filter(rng.randint(1, 6), ("a", "b"), ("r", "g", "b"), n_initial=rng.randint(1, 3),
                      p_multi=0.4, rng=rng)
    D = determinize(F)
    assert D.is_deterministic()
    for S in D.V:                                           # states are nonempty subsets of V(F)
        assert S and S <= F.V and D.c[S] == F.outputs_of(S)
    for s in strings_upto(F.Y, 6):
        assert F.in_language(s) == D.in_language(s)
        assert F.output(s) == D.output(s)
        if F.in_language(s):
            assert D.reach(s) == {F.reach(s)}               # the D-state is exactly V_F(s)


def test_determinize_empty_initial_set():
    F = Filter(V={0}, V0=set(), Y={"a"}, tau={(0, 0): {"a"}}, C={"r"}, c={0: {"r"}})
    assert determinize(F).n == 0


# ---------------------------------------------------------------- simulation checker

def brute_violation(Fp, F, max_len):
    """First violation of Definition 2 among strings of length <= max_len (shortlex)."""
    for s in strings_upto(F.Y, max_len):
        if F.in_language(s):
            if not Fp.in_language(s):
                return s, "crash"
            if not Fp.output(s) <= F.output(s):
                return s, "output"
    return None


def test_checker_hand_examples():
    F = small_nfa()
    D = determinize(F)
    assert output_simulates(F, F) and output_simulates(D, F) and output_simulates(F, D)
    # a one-state filter coloured r: ε has outputs {r,b} (ok) but 'a' has {g,b} (violation)
    one = Filter(V={0}, V0={0}, Y=F.Y, tau={(0, 0): F.Y}, C={"r"}, c={0: "r"})
    cex = simulation_counterexample(one, F)
    assert cex is not None and cex.kind == "output" and cex.string == ("a",)
    # crash: a filter with no transitions
    stub = Filter(V={0}, V0={0}, Y=F.Y, tau={}, C={"r"}, c={0: "r"})
    cex = simulation_counterexample(stub, F)
    assert cex.kind == "crash" and len(cex.string) == 1
    # union semantics in the simulating filter: two initial states r and b together
    # produce {r, b} on ε, which is allowed only because C(F, ε) = {r, b}
    two = Filter.from_transitions([], [0, 1], {0: "r", 1: "b"})
    eps_only = Filter.from_transitions([], [0, 1], {0: "r", 1: "b"})
    assert output_simulates(two, eps_only)
    G = Filter.from_transitions([], [0], {0: "r"})
    assert not output_simulates(two, G)                     # C(two, ε) = {r,b} not in {r}
    assert output_simulates(G, two)


@pytest.mark.parametrize("seed", range(60))
def test_checker_against_string_enumeration(seed):
    rng = random.Random(1000 + seed)
    F = random_filter(rng.randint(1, 4), ("a", "b"), ("r", "g"), n_initial=rng.randint(1, 2),
                      p_multi=0.4, rng=rng)
    det = rng.random() < 0.6
    Fp = random_filter(rng.randint(1, 3), ("a", "b"), ("r", "g"), deterministic=det,
                       n_initial=rng.randint(1, 2), p_multi=0.3, p_edge=0.8, rng=rng)
    cex = simulation_counterexample(Fp, F)
    if cex is None:
        assert brute_violation(Fp, F, 7) is None
    else:
        s = cex.string
        assert F.in_language(s)
        if cex.kind == "crash":
            assert not Fp.in_language(s)
        else:
            assert Fp.in_language(s) and not Fp.output(s) <= F.output(s)
        assert brute_violation(Fp, F, len(s) - 1) is None    # shortest witness
        assert brute_violation(Fp, F, len(s)) is not None


@pytest.mark.parametrize("seed", range(30))
def test_simulating_F_equals_simulating_its_determinisation(seed):
    rng = random.Random(500 + seed)
    F = random_filter(rng.randint(1, 5), ("a", "b"), ("r", "g", "b"), n_initial=2, p_multi=0.5, rng=rng)
    D = determinize(F)
    for _ in range(5):
        Fp = random_filter(rng.randint(1, 3), ("a", "b"), ("r", "g", "b"), deterministic=rng.random() < 0.7,
                           p_edge=0.9, rng=rng)
        assert output_simulates(Fp, F) == output_simulates(Fp, D)


def test_completion_never_breaks_simulation():
    rng = random.Random(7)
    hits = 0
    for _ in range(300):
        F = random_filter(rng.randint(1, 4), ("a", "b", "c"), ("r", "g"), n_initial=2, p_multi=0.5, rng=rng)
        Fp = random_deterministic_filter(rng.randint(1, 3), ("a", "b", "c"), ("r", "g"), p_edge=0.7, rng=rng)
        if output_simulates(Fp, F):
            hits += 1
            assert output_simulates(Fp.complete(), F)
    assert hits > 10


def test_simulation_relation_groups_information_states():
    F = small_nfa()
    D = determinize(F)
    W = D.single_output()
    rel = simulation_relation(W, F)
    assert all(rel[q] == {q} for q in W.V)                  # W is D itself


def test_random_generators_respect_flags():
    rng = random.Random(11)
    for _ in range(50):
        D = random_deterministic_filter(rng.randint(1, 7), ("a", "b", "c"), rng=rng)
        assert D.is_deterministic() and D.is_trim()
        F = random_filter(rng.randint(1, 7), n_initial=3, rng=rng)
        assert F.is_trim() and 1 <= len(F.V0) <= 3
