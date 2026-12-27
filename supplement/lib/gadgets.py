"""A small DSL for describing filters programmatically (e.g. candidate reduction
instances), plus every concrete construction of Zhang & Shell, arXiv:2107.07111v2.

Typical use::

    from gadgets import FilterBuilder, ALL, analyse
    b = FilterBuilder()
    s = b.state("s", "green", initial=True)
    w = b.wildcard("W")              # coloured with EVERY colour of the final filter
    b.loop(s, ["0", "1"])
    b.edge(s, "#", w)
    t = b.path(s, "01#", colours="red")   # fresh states spelling 0,1,# from s
    F = b.build()
    res = analyse(F)                  # prints |F|, |det F|, bounds, exact minimum, witness
    res.size, res.witness

Builder conventions: colours/observations may be a single atom (str, int) or a
list/tuple/set of atoms; ``ALL`` (colours) means "every colour of the final filter"
and is resolved at ``build()`` time, which makes "wildcard" vertices easy: a string
reaching a wildcard vertex is unconstrained (C(F, s) = C).
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from typing import Hashable, Iterable, Mapping, Optional, Sequence

from filters import Filter, as_set, determinize, sort_key

__all__ = [
    "ALL",
    "FilterBuilder",
    "union",
    "NFA",
    "analyse",
    "tabulate",
    "primes",
    "construction13",
    "construction13_formulas",
    "fig1_two_agents",
    "fig2_filter",
    "fig3a_filter",
    "fig3b_filter",
    "lemma8_filter",
    "theorem11_filter",
]


class _AllColours:
    def __repr__(self) -> str:
        return "ALL"


ALL = _AllColours()


class FilterBuilder:
    """Incrementally describe a filter; ``build()`` returns a validated :class:`Filter`."""

    def __init__(self, observations: Iterable = (), colours: Iterable = ()):
        self._colour: dict = {}
        self._initial: set = set()
        self._edges: dict = {}
        self._loop_all: set = set()
        self._Y: set = set(observations)
        self._C: set = set(colours)
        self._fresh = 0

    # -- states -------------------------------------------------------------------
    def fresh(self, prefix: str = "_s") -> str:
        while True:
            self._fresh += 1
            name = f"{prefix}{self._fresh}"
            if name not in self._colour:
                return name

    def state(self, name: Optional[Hashable] = None, colours=None, *, initial: bool = False) -> Hashable:
        """Declare (or re-declare with the same colours) a state; returns its name."""
        if name is None:
            name = self.fresh()
        if colours is None:
            raise ValueError("every state needs a nonempty colour set (or ALL)")
        cs = ALL if colours is ALL else as_set(colours)
        if cs is not ALL:
            if not cs:
                raise ValueError("empty colour set")
            self._C |= cs
        if name in self._colour and self._colour[name] != cs:
            raise ValueError(f"state {name!r} re-declared with different colours")
        self._colour[name] = cs
        if initial:
            self._initial.add(name)
        return name

    def states(self, names: Iterable, colours) -> list:
        return [self.state(n, colours) for n in names]

    def initial(self, *names) -> None:
        for n in names:
            self._need(n)
            self._initial.add(n)

    def wildcard(self, name: Optional[Hashable] = None, loop: bool = True) -> Hashable:
        """A vertex coloured with every colour (resolved at build); with ``loop`` it also
        carries self-loops on every observation, so all extensions stay unconstrained."""
        name = self.state(name if name is not None else self.fresh("_W"), ALL)
        if loop:
            self._loop_all.add(name)
        return name

    def _need(self, v) -> None:
        if v not in self._colour:
            raise KeyError(f"unknown state {v!r}; declare it with state() first")

    # -- transitions ----------------------------------------------------------------
    def edge(self, u: Hashable, ys, v: Hashable) -> None:
        """Add the observation(s) ``ys`` to tau(u, v)."""
        self._need(u)
        self._need(v)
        ys = as_set(ys)
        self._edges.setdefault((u, v), set()).update(ys)
        self._Y |= ys

    def edges(self, triples: Iterable[tuple]) -> None:
        for (u, ys, v) in triples:
            self.edge(u, ys, v)

    def loop(self, u: Hashable, ys) -> None:
        self.edge(u, ys, u)

    def loop_all(self, u: Hashable) -> None:
        """Self-loop on every observation of the final filter."""
        self._need(u)
        self._loop_all.add(u)

    def path(self, start: Hashable, word: Sequence, colours=None, end: Optional[Hashable] = None,
             prefix: str = "_p") -> Hashable:
        """Spell ``word`` from ``start`` through fresh intermediate states (coloured
        ``colours``); the last edge enters ``end`` (a fresh state if None).  A str
        word is a sequence of one-character observations.  Returns the end state."""
        word = tuple(word)
        if not word:
            raise ValueError("empty word")
        cur = start
        for i, y in enumerate(word):
            last = i == len(word) - 1
            if last and end is not None:
                nxt = end
            else:
                if colours is None:
                    raise ValueError("path() needs colours for its fresh states")
                nxt = self.state(self.fresh(prefix), colours)
            self.edge(cur, y, nxt)
            cur = nxt
        return cur

    def cycle(self, length: int, y, colours, names: Optional[Sequence] = None) -> list:
        """A directed cycle of ``length`` fresh states under observation(s) y."""
        if names is None:
            names = [self.fresh("_c") for _ in range(length)]
        vs = [self.state(nm, colours) for nm in names]
        for i in range(length):
            self.edge(vs[i], y, vs[(i + 1) % length])
        return vs

    def trie(self, root: Hashable, words: Iterable[Sequence], colours, leaf_colours=None,
             tag: Hashable = "trie") -> dict:
        """A deterministic prefix tree below ``root`` spelling every word; inner nodes
        get ``colours``, the node of word w gets ``leaf_colours(w)`` if given (else
        ``colours``).  Node names are (tag, prefix-tuple).  Returns {word: node}."""
        out: dict = {}
        words = [tuple(w) for w in words]
        full = set(words)
        for w in words:
            cur = root
            for i in range(1, len(w) + 1):
                pre = w[:i]
                name = (tag, pre)
                if name not in self._colour:
                    cs = leaf_colours(pre) if (leaf_colours is not None and pre in full) else colours
                    self.state(name, cs)
                self.edge(cur, w[i - 1], name)
                cur = name
            out[w] = cur
        return out

    def add_filter(self, F: Filter, tag: Hashable, initial: bool = True) -> dict:
        """Embed a copy of F with states renamed (tag, v); returns the renaming.
        With ``initial`` its initial states stay initial (disjoint union)."""
        mp = {v: (tag, v) for v in F.V}
        for v in F.V:
            self.state(mp[v], F.c[v])
        for (u, y, v) in F.transitions():
            self.edge(mp[u], y, mp[v])
        if initial:
            self.initial(*(mp[v] for v in F.V0))
        return mp

    # -- result -----------------------------------------------------------------------
    def build(self, trim: bool = True) -> Filter:
        C = set(self._C)
        if not C and any(cs is ALL for cs in self._colour.values()):
            raise ValueError("ALL used but no concrete colour declared")
        c = {v: (frozenset(C) if cs is ALL else cs) for v, cs in self._colour.items()}
        tau = {k: set(v) for k, v in self._edges.items()}
        for v in self._loop_all:
            tau.setdefault((v, v), set()).update(self._Y)
        F = Filter(V=set(self._colour), V0=self._initial, Y=self._Y, tau=tau, C=C, c=c)
        return F.trim() if trim else F


def union(*filters: Filter) -> Filter:
    """Disjoint union (initial states of all parts are initial):
    L_I = union of the L_I, and C(F, s) = union of the C(F_i, s)."""
    b = FilterBuilder()
    for i, F in enumerate(filters):
        b._Y |= set(F.Y)
        b.add_filter(F, i)
    return b.build()


# ---------------------------------------------------------------------------
# analysis helpers
# ---------------------------------------------------------------------------

def analyse(F: Filter, method: str = "auto", show: bool = True, **kw):
    """Exact minimum deterministic output-simulating filter, with a printed report."""
    from minimize import min_det
    r = min_det(F, method=method, **kw)
    if show:
        print(f"|V(F)| = {F.n}, deterministic = {F.is_deterministic()}")
        print(r.summary())
        print(r.witness.pretty())
    return r


def tabulate(family, params: Iterable, method: str = "auto", show: bool = True, **kw) -> list:
    """Run ``family(p)`` for each parameter and tabulate exact minima."""
    from minimize import min_det
    rows = []
    for p in params:
        F = family(p)
        r = min_det(F, method=method, **kw)
        rows.append({"param": p, "n": F.n, "det": r.det_size, "lb": r.lower_bound,
                     "ub": r.upper_bound, "min": r.size, "seconds": round(r.seconds, 3)})
        if show:
            print(rows[-1])
    return rows


# ---------------------------------------------------------------------------
# finite automata (for the paper's reductions)
# ---------------------------------------------------------------------------

@dataclass
class NFA:
    """(Q, Q0, Sigma, delta, A) with delta: dict (q, a) -> set of states."""
    states: set
    initial: set
    alphabet: set
    delta: dict
    accepting: set

    def post(self, S, a) -> frozenset:
        out: set = set()
        for q in S:
            out |= set(self.delta.get((q, a), ()))
        return frozenset(out)

    def accepts(self, w) -> bool:
        S = frozenset(self.initial)
        for a in w:
            S = self.post(S, a)
        return bool(S & set(self.accepting))

    def is_universal(self) -> bool:
        """L_A = Sigma* ?  (subset construction; exponential in general)."""
        start = frozenset(self.initial)
        seen = {start}
        stack = [start]
        while stack:
            S = stack.pop()
            if not S & set(self.accepting):
                return False
            for a in self.alphabet:
                T = self.post(S, a)
                if T not in seen:
                    seen.add(T)
                    stack.append(T)
        return True

    def is_deterministic(self) -> bool:
        return len(self.initial) == 1 and all(len(v) <= 1 for v in self.delta.values())


def lemma8_filter(A: NFA, z: str = "z") -> Filter:
    """Lemma 8 construction (paper, for PFM-DEC).  min_det(F) = 1 iff L_A(A) = Sigma*,
    and 2 otherwise (the 1-state minimiser is deterministic, so the same reduction
    also shows PFDM-DEC PSPACE-hard with k = 1)."""
    if z in A.alphabet:
        raise ValueError("z must be fresh")
    b = FilterBuilder(observations=A.alphabet)
    for q in A.states:
        b.state(("A", q), "green")
    b.initial(*(("A", q) for q in A.initial))
    for (q, a), ts in A.delta.items():
        for t in ts:
            b.edge(("A", q), a, ("A", t))
    v = b.state("v", "green", initial=True)
    b.loop(v, list(A.alphabet))
    w = b.state("w", "green")
    for q in A.accepting:
        b.edge(("A", q), z, w)
    u = b.state("u", "blue")
    b.edge(v, z, u)
    return b.build()


def theorem11_filter(dfas: Sequence[NFA], z: str = "z") -> Filter:
    """Theorem 11 construction (DFA-union universality -> PFDM-DEC with k = 1).

    Each DFA is completed with a trap state, the copies are united (all initial
    states initial), accepting copies are green, the others red, and a fresh green
    state is entered under z from ONE accepting state.  We pick a *reachable*
    accepting state; if none exists the construction is undefined (and the union is
    trivially not universal) -- a precondition the paper leaves implicit.
    """
    sigma = set().union(*(set(D.alphabet) for D in dfas))
    if z in sigma:
        raise ValueError("z must be fresh")
    b = FilterBuilder(observations=sigma)
    goal = None
    for i, D in enumerate(dfas):
        if not D.is_deterministic():
            raise ValueError("theorem11_filter expects DFAs")
        trap = ("trap", i)
        for q in D.states:
            b.state((i, q), "green" if q in D.accepting else "red")
        need_trap = False
        for q in D.states:
            for a in sigma:
                ts = D.delta.get((q, a), set())
                if ts:
                    b.edge((i, q), a, (i, next(iter(ts))))
                else:
                    need_trap = True
        if need_trap:
            b.state(trap, "red")
            b.loop(trap, list(sigma))
            for q in D.states:
                for a in sigma:
                    if not D.delta.get((q, a)):
                        b.edge((i, q), a, trap)
        b.initial(*((i, q) for q in D.initial))
    F0 = b.build(trim=True)
    for i, D in enumerate(dfas):
        for q in sorted(D.accepting, key=sort_key):
            if (i, q) in F0.V:
                goal = (i, q)
                break
        if goal is not None:
            break
    if goal is None:
        raise ValueError("no reachable accepting state: the union is empty (not universal)")
    b.state("g_z", "green")
    b.edge(goal, z, "g_z")
    return b.build()


# ---------------------------------------------------------------------------
# the paper's concrete examples
# ---------------------------------------------------------------------------

def primes(r: int) -> list:
    """The first r primes."""
    out: list = []
    p = 2
    while len(out) < r:
        if all(p % q for q in out if q * q <= p):
            out.append(p)
        p += 1
    return out


def construction13(r: int) -> Filter:
    """Construction 13 (Fig. 5a): a black initial state; for each row i = 1..r an
    a-cycle of p_i white states q(i,1..p_i) entered at q(i,1); each q(i,j) has an
    x_i-transition to a child p(i,j) coloured o_j."""
    ps = primes(r)
    b = FilterBuilder()
    init = b.state("init", "black", initial=True)
    for i, p in enumerate(ps, start=1):
        qs = [b.state(("q", i, j), "white") for j in range(1, p + 1)]
        b.edge(init, "a", qs[0])
        for j in range(p):
            b.edge(qs[j], "a", qs[(j + 1) % p])
            child = b.state(("p", i, j + 1), f"o{j + 1}")
            b.edge(qs[j], f"x{i}", child)
    return b.build()


def construction13_formulas(r: int) -> dict:
    """The paper's counts: n = 2 S(r) + 1 input states, z = 1 + P(r) + p_r minimiser
    states (S = sum, P = primorial); also |determinize| = 1 + P(r) + S(r)."""
    ps = primes(r)
    S = sum(ps)
    P = 1
    for p in ps:
        P *= p
    return {"n": 2 * S + 1, "det": 1 + P + S, "z": 1 + P + ps[-1], "S": S, "P": P, "p_r": ps[-1]}


def fig1_two_agents(initial: Iterable[str] = ("01", "10")) -> Filter:
    """Fig. 1b: two agents in a ring of sectors 0,1,2 with beams a (0|1), b (1|2),
    c (2|0).  State 'ij' = agent 1 in sector i, agent 2 in sector j; red iff i == j.
    The paper's Fig. 1c/1d use the initial information state {01,10}
    (the drawing of Fig. 1b marks only '01')."""
    beams = {"a": {0, 1}, "b": {1, 2}, "c": {2, 0}}
    b = FilterBuilder()
    for i in range(3):
        for j in range(3):
            b.state(f"{i}{j}", "red" if i == j else "cyan")
    for i in range(3):
        for j in range(3):
            for y, ends in beams.items():
                if i in ends:
                    (i2,) = ends - {i}
                    b.edge(f"{i}{j}", y, f"{i2}{j}")
                if j in ends:
                    (j2,) = ends - {j}
                    b.edge(f"{i}{j}", y, f"{i}{j2}")
    b.initial(*initial)
    return b.build()


def fig2_filter(m: int = 4) -> Filter:
    """Fig. 2a (m = 4): initial 'x' with a self-loop on {0,1}, x --1--> q0 and a chain
    q0 --0,1--> q1 --0,1--> ... --0,1--> q_{m-1}; all colours distinct.
    determinize has 2^m states; every string reaches x, so the minimum is 1."""
    palette = ["red", "gray", "teal", "cyan"] + [f"col{i}" for i in range(4, m)]
    b = FilterBuilder()
    x = b.state("x", "yellow", initial=True)
    b.loop(x, ["0", "1"])
    qs = [b.state(f"q{i}", palette[i]) for i in range(m)]
    b.edge(x, "1", qs[0])
    for i in range(m - 1):
        b.edge(qs[i], ["0", "1"], qs[i + 1])
    return b.build()


def fig3a_filter() -> Filter:
    """Fig. 3a: 19-state deterministic filter with five two-coloured leaves."""
    b = FilterBuilder()
    r = b.state("r", "white", initial=True)
    mids = {y: b.state(y.upper(), "lightblue") for y in "abcde"}
    for y, m in mids.items():
        b.edge(r, y, m)
    leaf = lambda name, cols: b.state(name, cols)  # noqa: E731
    red = leaf("L_red", "red")
    yellow = leaf("L_yellow", "yellow")
    A, B, C, D, E = (mids[y] for y in "abcde")
    b.edge(A, "a", leaf("L_Aa", "green"))
    b.edge(A, "c", leaf("L_Ac", {"purple", "teal"}))
    b.edge(A, "b", red)
    b.edge(B, "b", red)
    b.edge(B, "a", leaf("L_Ba", "brown"))
    b.edge(B, "c", leaf("L_Bc", {"cream", "purple"}))
    b.edge(C, "a", leaf("L_Ca", "khaki"))
    b.edge(C, "b", leaf("L_Cb", {"red", "yellow"}))
    b.edge(C, "c", leaf("L_Cc", "purple"))
    b.edge(D, "a", leaf("L_Da", {"khaki", "brown"}))
    b.edge(D, "c", leaf("L_Dc", "cream"))
    b.edge(D, "b", yellow)
    b.edge(E, "b", yellow)
    b.edge(E, "a", leaf("L_Ea", {"green", "khaki"}))
    b.edge(E, "c", leaf("L_Ec", "teal"))
    return b.build()


def fig3b_filter() -> Filter:
    """Fig. 3b: the paper's 13-state nondeterministic minimiser of Fig. 3a."""
    b = FilterBuilder()
    r = b.state("r", "white", initial=True)
    M = [b.state(f"M{i}", "lightblue") for i in range(1, 5)]
    b.edge(r, ["a", "e"], M[0])
    b.edge(r, ["a", "b", "c"], M[1])
    b.edge(r, ["b", "d"], M[2])
    b.edge(r, ["c", "d", "e"], M[3])
    b.edge(M[0], "a", b.state("green", "green"))
    b.edge(M[0], "c", b.state("teal", "teal"))
    b.edge(M[1], "b", b.state("red", "red"))
    b.edge(M[1], "c", b.state("purple", "purple"))
    b.edge(M[2], "a", b.state("brown", "brown"))
    b.edge(M[2], "c", b.state("cream", "cream"))
    b.edge(M[3], "b", b.state("yellow", "yellow"))
    b.edge(M[3], "a", b.state("khaki", "khaki"))
    return b.build()
