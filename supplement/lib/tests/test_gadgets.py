"""Tests of the gadget DSL (FilterBuilder & friends)."""
import itertools
import json

import pytest

from filters import Filter, output_simulates, strings_upto
from gadgets import ALL, FilterBuilder, analyse, construction13, tabulate, union

pytest.importorskip("pysat")


def test_builder_basics():
    b = FilterBuilder()
    s = b.state("s", "red", initial=True)
    t = b.state("t", {"green", "blue"})
    b.edge(s, ["a", "b"], t)
    b.loop(t, "a")
    end = b.path(t, "ba", colours="red")
    ring = b.cycle(3, "c", "blue")
    b.edge(end, "c", ring[0])
    F = b.build()
    assert F.V0 == {"s"} and F.reach("a") == {"t"} and F.reach("b") == {"t"}
    assert F.output("aaa") == {"green", "blue"}
    assert F.output("bba") == {"red"}
    assert F.reach("bbac") == {ring[0]} and F.reach("bbaccc") == {ring[2]}
    assert F.reach("bbacccc") == {ring[0]}
    assert F.is_deterministic()
    with pytest.raises(ValueError):
        b.state("s", "green")                          # re-declared with other colours
    with pytest.raises(KeyError):
        b.edge("s", "a", "nope")


def test_builder_trims_by_default():
    b = FilterBuilder()
    b.state(0, "r", initial=True)
    b.state(1, "g")
    assert b.build().V == {0}
    assert b.build(trim=False).V == {0, 1}


def test_wildcard_resolves_to_all_colours_and_loops():
    b = FilterBuilder()
    s = b.state("s", "r", initial=True)
    w = b.wildcard("W")
    b.edge(s, "x", w)
    b.state("u", "g")
    b.edge(s, "y", "u")
    F = b.build()
    assert F.c["W"] == {"r", "g"} == F.C
    for tail in strings_upto(F.Y, 3):
        assert F.output(("x",) + tail) == {"r", "g"}   # unconstrained forever


def equality_checker(n):
    """Strings x#y with |x| = |y| = n.  A main branch outputs 'A' at the end; an error
    branch guesses a position i, remembers x_i, and jumps to a wildcard if y_i differs.
    Hence C(F, x#y) = {A} if x == y and = C otherwise (co-nondeterminism for free)."""
    b = FilterBuilder(colours={"A", "B"})
    main = [b.state(("m", i), "B", initial=(i == 0)) for i in range(2 * n + 2)]
    for i in range(n):
        b.edge(main[i], ["0", "1"], main[i + 1])
    b.edge(main[n], "#", main[n + 1])
    for i in range(n + 1, 2 * n + 1):
        b.edge(main[i], ["0", "1"], main[i + 1])
    b.state("end", "A")
    b.edge(main[2 * n + 1], "$", "end")
    W = b.wildcard("W")
    for i in range(n):                                  # guess position i
        for bit in "01":
            chain = [b.state(("e", i, bit, j), "B") for j in range(2 * n + 1)]
            # branch: read x (remembering x_i = bit), then '#', then y up to position i
            b.edge(main[i], bit, chain[i + 1])
            for j in range(i + 1, n):
                b.edge(chain[j], ["0", "1"], chain[j + 1])
            b.edge(chain[n], "#", chain[n + 1])
            for j in range(n + 1, n + 1 + i):
                b.edge(chain[j], ["0", "1"], chain[j + 1])
            other = "1" if bit == "0" else "0"
            b.edge(chain[n + 1 + i], other, W)          # mismatch detected
    return b.build()


def test_wildcard_trick_constrains_only_error_free_strings():
    n = 2
    F = equality_checker(n)
    for x in itertools.product("01", repeat=n):
        for y in itertools.product("01", repeat=n):
            s = x + ("#",) + y + ("$",)
            out = F.output(s)
            assert F.in_language(s)
            assert out == ({"A"} if x == y else {"A", "B"})
    res = analyse(F, show=False)
    assert res.optimal and output_simulates(res.witness, F)


def test_trie_and_union():
    b = FilterBuilder()
    r = b.state("r", "inner", initial=True)
    words = ["00", "01", "1"]
    leaves = b.trie(r, words, "inner", leaf_colours=lambda w: "".join(w))
    F = b.build()
    for w in words:
        assert F.reach(w) == {leaves[tuple(w)]} and F.output(w) == {w}
    G = Filter.from_transitions([("g", "0", "h")], ["g"], {"g": "x", "h": "y"})
    U = union(F, G)
    for s in strings_upto({"0", "1"}, 3):
        assert U.output(s) == F.output(s) | G.output(s)
        assert U.in_language(s) == (F.in_language(s) or G.in_language(s))


def test_analyse_and_tabulate(capsys):
    res = analyse(construction13(2))
    assert res.size == 10
    printed = capsys.readouterr().out
    assert "min deterministic size = 10" in printed
    rows = tabulate(construction13, [1, 2, 3], show=False)
    assert [r["min"] for r in rows] == [5, 10, 36]
    assert [r["det"] for r in rows] == [5, 12, 41]


def test_cli_roundtrip(tmp_path, capsys):
    import minimize
    p = tmp_path / "f.json"
    p.write_text(construction13(2).to_json())
    assert minimize._main([str(p)]) == 0
    assert "min deterministic size = 10" in capsys.readouterr().out
