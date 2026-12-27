"""Combinatorial (procrustean) filters, exactly as defined in

    Yulin Zhang and Dylan A. Shell, "On nondeterminism in combinatorial filters",
    ICRA 2022, arXiv:2107.07111v2, Section III (Definitions 1 and 2).

A filter is a tuple F = (V, V0, Y, tau, C, c) where

    V    finite set of states (any hashable Python objects),
    V0   subset of V, the initial states (several are allowed),
    Y    finite set of observations,
    tau  V x V -> 2^Y, the transition function (stored sparsely: a dict mapping
         (u, v) to a frozenset of observations; missing pairs mean the empty set),
    C    finite set of outputs ("colours"),
    c    V -> 2^C minus {emptyset}: every vertex carries a NONEMPTY set of colours
         (multi-output vertices are allowed).

Semantics (paper, Section III):
    * a string s = y1...yn reaches w from v if there are w0 = v, ..., wn = w with
      y_i in tau(w_{i-1}, w_i);
    * V_F(s) = set of states reached by s from SOME initial state; V_F(eps) = V0;
    * s crashes iff V_F(s) is empty; L_I(F) = {s : V_F(s) nonempty} (prefix closed);
    * C(F, s) = union of c(v) over v in V_F(s)            (union semantics);
    * F is deterministic iff |V0| = 1 and for all v1 and v2 != v3,
      tau(v1, v2) and tau(v1, v3) are disjoint;
    * F' output-simulates F iff (i) L_I(F) is a subset of L_I(F') and
      (ii) C(F', s) is a subset of C(F, s) for every s in L_I(F).

Convenience convention for "collections": wherever a set of observations or a set
of colours is expected, a ``str`` (or any non-iterable object) is treated as a
single element, while list/tuple/set/frozenset are treated as collections.  If you
want a tuple to be ONE colour/observation, wrap it: ``{("o", 1)}``.

Strings (observation sequences) are given as tuples/lists of observations; a
Python ``str`` is read as a sequence of one-character observations.
"""

from __future__ import annotations

import itertools
import json
import random
from collections import deque
from dataclasses import dataclass
from typing import Any, Hashable, Iterable, Iterator, Mapping, Optional, Sequence

__all__ = [
    "Filter",
    "Counterexample",
    "sort_key",
    "as_set",
    "as_string",
    "determinize",
    "simulation_counterexample",
    "output_simulates",
    "output_equivalent",
    "simulation_relation",
    "strings_upto",
    "random_filter",
    "random_deterministic_filter",
]


# ---------------------------------------------------------------------------
# small helpers
# ---------------------------------------------------------------------------

def sort_key(x: Any):
    """A total order on heterogeneous hashables (ints, strs, tuples, frozensets...)."""
    if isinstance(x, bool):
        return (0, int(x))
    if isinstance(x, (int, float)):
        return (0, x)
    if isinstance(x, str):
        return (1, x)
    if isinstance(x, tuple):
        return (2, tuple(sort_key(e) for e in x))
    if isinstance(x, (frozenset, set)):
        return (3, tuple(sorted(sort_key(e) for e in x)))
    return (4, type(x).__name__, repr(x))


def _sorted(xs: Iterable) -> list:
    return sorted(xs, key=sort_key)


def as_set(x: Any) -> frozenset:
    """Interpret ``x`` as a set of atoms (see the module docstring)."""
    if isinstance(x, (str, bytes)):
        return frozenset([x])
    if isinstance(x, (list, tuple, set, frozenset)):
        return frozenset(x)
    try:
        iter(x)
    except TypeError:
        return frozenset([x])
    return frozenset(x)


def as_string(s: Any) -> tuple:
    """Interpret ``s`` as an observation sequence (a str is a sequence of chars)."""
    if isinstance(s, str):
        return tuple(s)
    return tuple(s)


def _fmt_string(s: Sequence) -> str:
    if len(s) == 0:
        return "ε"
    if all(isinstance(y, str) and len(y) == 1 for y in s):
        return "".join(s)
    return " ".join(str(y) for y in s)


def _fmt_set(S: Iterable) -> str:
    return "{" + ",".join(str(e) for e in _sorted(S)) + "}"


# ---------------------------------------------------------------------------
# the filter data type
# ---------------------------------------------------------------------------

@dataclass(frozen=True, eq=False)
class Filter:
    """A p-filter F = (V, V0, Y, tau, C, c) (paper, Definition 1).

    ``tau`` maps pairs (u, v) to collections of observations; ``c`` maps every
    state to a nonempty collection of colours.  Arguments are validated and
    normalised to frozensets.  Instances are immutable; all operations return new
    filters.  Equality is identity; use :meth:`canonical_form` to compare
    deterministic filters up to isomorphism.
    """

    V: frozenset
    V0: frozenset
    Y: frozenset
    tau: Mapping
    C: frozenset
    c: Mapping

    # -- construction -------------------------------------------------------
    def __post_init__(self) -> None:
        V = frozenset(self.V)
        V0 = frozenset(self.V0)
        Y = frozenset(self.Y)
        C = frozenset(self.C)
        if not V0 <= V:
            raise ValueError(f"initial states {set(V0 - V)} are not states")
        tau: dict = {}
        for key, ys in dict(self.tau).items():
            try:
                u, v = key
            except (TypeError, ValueError):
                raise ValueError(f"tau key {key!r} is not a pair (u, v)") from None
            if u not in V or v not in V:
                raise ValueError(f"tau({u!r},{v!r}) mentions a non-state")
            ys = as_set(ys)
            if not ys <= Y:
                raise ValueError(f"tau({u!r},{v!r}) uses observations {set(ys - Y)} not in Y")
            if ys:
                tau[(u, v)] = ys
        cmap = dict(self.c)
        extra = set(cmap) - V
        if extra:
            raise ValueError(f"colours given for non-states {extra}")
        c: dict = {}
        for v in V:
            if v not in cmap:
                raise ValueError(f"state {v!r} has no output (c(v) must be nonempty)")
            cs = as_set(cmap[v])
            if not cs:
                raise ValueError(f"state {v!r} has an empty output set; c : V -> 2^C minus {{∅}}")
            if not cs <= C:
                raise ValueError(f"state {v!r} has colours {set(cs - C)} not in C")
            c[v] = cs
        succ: dict = {v: {} for v in V}
        for (u, v), ys in tau.items():
            for y in ys:
                succ[u].setdefault(y, set()).add(v)
        succ = {u: {y: frozenset(t) for y, t in d.items()} for u, d in succ.items()}
        object.__setattr__(self, "V", V)
        object.__setattr__(self, "V0", V0)
        object.__setattr__(self, "Y", Y)
        object.__setattr__(self, "C", C)
        object.__setattr__(self, "tau", tau)
        object.__setattr__(self, "c", c)
        object.__setattr__(self, "_succ", succ)

    @classmethod
    def from_transitions(
        cls,
        transitions: Iterable[tuple],
        initial: Iterable,
        colours: Mapping,
        *,
        states: Optional[Iterable] = None,
        observations: Optional[Iterable] = None,
        colour_set: Optional[Iterable] = None,
    ) -> "Filter":
        """Build a filter from triples (u, y, v) meaning y in tau(u, v).

        ``colours`` maps each state to its colour(s).  V, Y and C are inferred
        unless given explicitly.
        """
        tau: dict = {}
        V = set(states) if states is not None else set()
        Yset = set(observations) if observations is not None else set()
        for (u, y, v) in transitions:
            tau.setdefault((u, v), set()).add(y)
            V.add(u)
            V.add(v)
            if observations is None:
                Yset.add(y)
        V |= set(initial)
        V |= set(colours)
        cmap = {v: as_set(colours[v]) for v in colours}
        Cset = set(colour_set) if colour_set is not None else set().union(*cmap.values()) if cmap else set()
        return cls(V=V, V0=frozenset(initial), Y=Yset, tau=tau, C=Cset, c=cmap)

    # -- basic queries --------------------------------------------------------
    def __len__(self) -> int:
        return len(self.V)

    @property
    def n(self) -> int:
        """Number of states |V|."""
        return len(self.V)

    def succ(self, v: Hashable, y: Hashable) -> frozenset:
        """{w : y in tau(v, w)}."""
        return self._succ[v].get(y, frozenset())

    def enabled(self, v: Hashable) -> frozenset:
        """Observations with at least one outgoing transition from v."""
        return frozenset(self._succ[v])

    def post(self, S: Iterable, y: Hashable) -> frozenset:
        """Successor set of a set of states under y (subset construction step)."""
        out: set = set()
        for v in S:
            t = self._succ[v].get(y)
            if t:
                out |= t
        return frozenset(out)

    def outputs_of(self, S: Iterable) -> frozenset:
        """Union of c(v) over v in S (empty for S empty)."""
        out: set = set()
        for v in S:
            out |= self.c[v]
        return frozenset(out)

    def transitions(self) -> Iterator[tuple]:
        """All triples (u, y, v) with y in tau(u, v), in a deterministic order."""
        for (u, v) in _sorted(self.tau):
            for y in _sorted(self.tau[(u, v)]):
                yield (u, y, v)

    @property
    def num_transitions(self) -> int:
        return sum(len(ys) for ys in self.tau.values())

    def sorted_states(self) -> list:
        return _sorted(self.V)

    def sorted_observations(self) -> list:
        return _sorted(self.Y)

    # -- string semantics -------------------------------------------------------
    def reach(self, s: Any, start: Optional[Iterable] = None) -> frozenset:
        """V_F(s): the states reached by s from some initial state (or from ``start``)."""
        S = frozenset(self.V0 if start is None else start)
        for y in as_string(s):
            S = self.post(S, y)
            if not S:
                break
        return S

    def crashes(self, s: Any) -> bool:
        return not self.reach(s)

    def in_language(self, s: Any) -> bool:
        """s in L_I(F)."""
        return bool(self.reach(s))

    def output(self, s: Any) -> frozenset:
        """C(F, s) = union of c(v) over V_F(s) (empty if s crashes)."""
        return self.outputs_of(self.reach(s))

    # -- structural predicates --------------------------------------------------
    def is_deterministic(self) -> bool:
        """|V0| = 1 and no state has two distinct successors sharing an observation."""
        if len(self.V0) != 1:
            return False
        return all(len(t) == 1 for d in self._succ.values() for t in d.values())

    def is_single_output(self) -> bool:
        return all(len(cs) == 1 for cs in self.c.values())

    def is_complete(self) -> bool:
        """Every state has an outgoing transition for every observation in Y."""
        return all(set(self._succ[v]) >= set(self.Y) for v in self.V)

    def reachable(self) -> frozenset:
        seen = set(self.V0)
        stack = list(self.V0)
        while stack:
            u = stack.pop()
            for t in self._succ[u].values():
                for w in t:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
        return frozenset(seen)

    def is_trim(self) -> bool:
        return self.reachable() == self.V

    # -- transformations --------------------------------------------------------
    def restrict(self, keep: Iterable) -> "Filter":
        keep = frozenset(keep)
        tau = {(u, v): ys for (u, v), ys in self.tau.items() if u in keep and v in keep}
        return Filter(V=keep, V0=self.V0 & keep, Y=self.Y, tau=tau, C=self.C,
                      c={v: self.c[v] for v in keep})

    def trim(self) -> "Filter":
        """Remove the states that no string reaches from an initial state."""
        return self.restrict(self.reachable())

    def with_colours(self, c: Mapping, C: Optional[Iterable] = None) -> "Filter":
        """Same transition structure, new output function."""
        return Filter(V=self.V, V0=self.V0, Y=self.Y, tau=self.tau,
                      C=self.C if C is None else C, c=c)

    def relabel(self, mapping: Optional[Mapping] = None) -> tuple["Filter", dict]:
        """Rename states.  Default: 0..n-1 in BFS order from the initial states
        (observations in sorted order); unreachable states come last.
        Returns (new filter, old->new mapping)."""
        if mapping is None:
            order: list = []
            seen: set = set()
            queue = deque(_sorted(self.V0))
            seen.update(queue)
            Ys = self.sorted_observations()
            while queue:
                u = queue.popleft()
                order.append(u)
                for y in Ys:
                    for w in _sorted(self.succ(u, y)):
                        if w not in seen:
                            seen.add(w)
                            queue.append(w)
            for u in self.sorted_states():
                if u not in seen:
                    order.append(u)
            mapping = {u: i for i, u in enumerate(order)}
        mp = dict(mapping)
        if len(set(mp[v] for v in self.V)) != len(self.V):
            raise ValueError("relabelling is not injective")
        tau: dict = {}
        for (u, v), ys in self.tau.items():
            tau.setdefault((mp[u], mp[v]), set()).update(ys)
        F = Filter(V={mp[v] for v in self.V}, V0={mp[v] for v in self.V0}, Y=self.Y,
                   tau=tau, C=self.C, c={mp[v]: self.c[v] for v in self.V})
        return F, mp

    def complete(self) -> "Filter":
        """For a deterministic filter: add self-loops for every missing (state, observation).

        This keeps determinism and the number of states, and never breaks output
        simulation of any filter G that this filter already output-simulates
        (a string that crashes here cannot be in L_I(G), and L_I(G) is prefix-closed).
        """
        if not self.is_deterministic():
            raise ValueError("complete() is only meaningful for deterministic filters")
        tau = {k: set(v) for k, v in self.tau.items()}
        for v in self.V:
            for y in self.Y - set(self._succ[v]):
                tau.setdefault((v, v), set()).add(y)
        return Filter(V=self.V, V0=self.V0, Y=self.Y, tau=tau, C=self.C, c=self.c)

    def single_output(self, choose=None) -> "Filter":
        """Keep one colour per vertex (``choose(v, colours)`` or the least colour)."""
        if choose is None:
            def choose(v, cs):  # noqa: E306
                return _sorted(cs)[0]
        return self.with_colours({v: {choose(v, self.c[v])} for v in self.V})

    def determinize(self) -> "Filter":
        """Power-set construction; see :func:`determinize`."""
        return determinize(self)

    # -- comparison ---------------------------------------------------------------
    def canonical_form(self) -> tuple:
        """A complete isomorphism invariant for (trim parts of) deterministic filters."""
        if not self.is_deterministic():
            raise ValueError("canonical_form() needs a deterministic filter")
        F, _ = self.trim().relabel()
        Ys = F.sorted_observations()
        rows = []
        for v in range(F.n):
            row = tuple((sort_key(y), next(iter(F.succ(v, y)))) for y in Ys if F.succ(v, y))
            rows.append((tuple(sorted(sort_key(o) for o in F.c[v])), row))
        return tuple(rows)

    # -- serialisation / display ----------------------------------------------------
    def to_dict(self) -> dict:
        return {
            "states": self.sorted_states(),
            "initial": _sorted(self.V0),
            "observations": self.sorted_observations(),
            "colours": _sorted(self.C),
            "transitions": [list(t) for t in self.transitions()],
            "output": [[v, _sorted(self.c[v])] for v in self.sorted_states()],
        }

    def to_json(self, **kw) -> str:
        return json.dumps(self.to_dict(), default=_json_default, **kw)

    @classmethod
    def from_dict(cls, d: Mapping) -> "Filter":
        tup = _detuple
        states = [tup(v) for v in d.get("states", [])]
        trans = [(tup(u), tup(y), tup(v)) for (u, y, v) in d["transitions"]]
        out = {tup(v): frozenset(tup(o) for o in cs) for (v, cs) in d["output"]}
        return cls.from_transitions(
            trans, [tup(v) for v in d["initial"]], out, states=states,
            observations=[tup(y) for y in d["observations"]] if "observations" in d else None,
            colour_set=[tup(o) for o in d["colours"]] if "colours" in d else None,
        )

    @classmethod
    def from_json(cls, s: str) -> "Filter":
        return cls.from_dict(json.loads(s))

    def pretty(self, max_states: int = 60) -> str:
        """Human-readable listing (deterministic order)."""
        lines = [f"Filter: |V|={self.n}, |V0|={len(self.V0)}, |Y|={len(self.Y)}, |C|={len(self.C)}, "
                 f"{'deterministic' if self.is_deterministic() else 'nondeterministic'}"]
        Ys = self.sorted_observations()
        for i, v in enumerate(self.sorted_states()):
            if i >= max_states:
                lines.append(f"  ... ({self.n - max_states} more states)")
                break
            mark = "->" if v in self.V0 else "  "
            outs = []
            for y in Ys:
                t = self.succ(v, y)
                if t:
                    outs.append(f"{y}->{_fmt_set(t) if len(t) > 1 else str(next(iter(t)))}")
            lines.append(f"  {mark} {v}  c={_fmt_set(self.c[v])}  " + "  ".join(outs))
        return "\n".join(lines)

    def to_dot(self, name: str = "F") -> str:
        """Graphviz source."""
        ids = {v: f"s{i}" for i, v in enumerate(self.sorted_states())}
        out = [f"digraph {name} {{", "  rankdir=LR;", '  node [shape=box];']
        for v in self.sorted_states():
            label = f"{v}\\n{_fmt_set(self.c[v])}"
            out.append(f'  {ids[v]} [label="{label}"];')
        for i, v in enumerate(_sorted(self.V0)):
            out.append(f'  init{i} [shape=point]; init{i} -> {ids[v]};')
        for (u, v) in _sorted(self.tau):
            out.append(f'  {ids[u]} -> {ids[v]} [label="{",".join(str(y) for y in _sorted(self.tau[(u, v)]))}"];')
        out.append("}")
        return "\n".join(out)

    def __repr__(self) -> str:
        kind = "det" if self.is_deterministic() else "nondet"
        return f"<Filter {kind} |V|={self.n} |V0|={len(self.V0)} |Y|={len(self.Y)} |C|={len(self.C)}>"


def _json_default(o):
    if isinstance(o, (frozenset, set)):
        return _sorted(o)
    if isinstance(o, tuple):
        return list(o)
    raise TypeError(f"not JSON serialisable: {o!r}")


def _detuple(x):
    if isinstance(x, list):
        return tuple(_detuple(e) for e in x)
    return x


# ---------------------------------------------------------------------------
# power-set determinisation
# ---------------------------------------------------------------------------

def determinize(F: Filter) -> Filter:
    """Power-set construction (restricted to reachable, nonempty subsets).

    States of the result D are frozensets S of states of F (exactly the sets
    V_F(s) for s in L_I(F)); the initial state is V0; S --y--> post(S, y) when
    the latter is nonempty; and the output of S is the UNION of c(v), v in S.
    Hence L_I(D) = L_I(F) and C(D, s) = C(F, s) for every string s, so for every
    filter F': F' output-simulates F  <=>  F' output-simulates D.
    If V0 is empty the result is the empty filter (L_I(F) is empty).
    """
    if not F.V0:
        return Filter(V=(), V0=(), Y=F.Y, tau={}, C=F.C, c={})
    start = frozenset(F.V0)
    seen = {start}
    queue = deque([start])
    tau: dict = {}
    Ys = F.sorted_observations()
    while queue:
        S = queue.popleft()
        for y in Ys:
            T = F.post(S, y)
            if T:
                tau.setdefault((S, T), set()).add(y)
                if T not in seen:
                    seen.add(T)
                    queue.append(T)
    c = {S: F.outputs_of(S) for S in seen}
    return Filter(V=seen, V0={start}, Y=F.Y, tau=tau, C=F.C, c=c)


# ---------------------------------------------------------------------------
# exact output-simulation checking (product of subset constructions)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Counterexample:
    """Witness that F' does NOT output-simulate F.

    kind == "crash":  string in L_I(F) on which F' crashes (violates (i));
    kind == "output": string in L_I(F) with C(F', s) not a subset of C(F, s) (violates (ii)).
    ``string`` is a shortest witness.
    """
    string: tuple
    kind: str
    F_states: frozenset
    Fp_states: frozenset
    F_output: frozenset
    Fp_output: frozenset

    def __str__(self) -> str:
        s = _fmt_string(self.string)
        if self.kind == "crash":
            return f"string {s!r} is in L_I(F) (reaches {_fmt_set(self.F_states)}) but crashes on F'"
        return (f"string {s!r}: C(F',s)={_fmt_set(self.Fp_output)} is not a subset of "
                f"C(F,s)={_fmt_set(self.F_output)}")


def simulation_counterexample(Fp: Filter, F: Filter) -> Optional[Counterexample]:
    """Return None iff Fp output-simulates F; otherwise a shortest counterexample.

    Exact for arbitrary (nondeterministic, multi-output, multi-initial) F and Fp:
    the pairs (V_F(s), V_Fp(s)) for s in L_I(F) are exactly the pairs reachable
    in the product of the two subset constructions from (V0(F), V0(Fp)) through
    pairs whose first component is nonempty (L_I(F) is prefix-closed).  Both
    conditions of Definition 2 are checked on every such pair, in BFS order, so
    a returned witness is of minimum length.  Cost: O(#reachable pairs * |Y|);
    when Fp is deterministic #pairs <= |determinize(F)| * (|V(Fp)| + 1).
    """
    if not F.V0:
        return None  # L_I(F) is empty
    start = (frozenset(F.V0), frozenset(Fp.V0))
    parent: dict = {start: None}
    queue = deque([start])
    Ys = _sorted(F.Y)

    def path(node) -> tuple:
        out = []
        while parent[node] is not None:
            node, y = parent[node]
            out.append(y)
        return tuple(reversed(out))

    while queue:
        node = queue.popleft()
        S, Sp = node
        if not Sp:
            return Counterexample(path(node), "crash", S, Sp, F.outputs_of(S), frozenset())
        outF = F.outputs_of(S)
        outP = Fp.outputs_of(Sp)
        if not outP <= outF:
            return Counterexample(path(node), "output", S, Sp, outF, outP)
        for y in Ys:
            S2 = F.post(S, y)
            if not S2:
                continue
            Sp2 = Fp.post(Sp, y) if y in Fp.Y else frozenset()
            nxt = (S2, Sp2)
            if nxt not in parent:
                parent[nxt] = (node, y)
                queue.append(nxt)
    return None


def output_simulates(Fp: Filter, F: Filter) -> bool:
    """True iff Fp output-simulates F (paper, Definition 2).  Exact."""
    return simulation_counterexample(Fp, F) is None


def output_equivalent(F1: Filter, F2: Filter) -> bool:
    """Mutual output simulation."""
    return output_simulates(F1, F2) and output_simulates(F2, F1)


def simulation_relation(Fp: Filter, F: Filter) -> dict:
    """For deterministic Fp: map each state q of Fp to the set of D-states
    (frozensets V_F(s)) of the strings s in L_I(F) that reach q in Fp.

    This is the relation R = {(V_F(s), V_Fp(s)) : s in L_I(F)} grouped by q; it is
    useful to see which information states an optimal minimiser merges.
    Raises ValueError if Fp is not deterministic or does not output-simulate F.
    """
    if not Fp.is_deterministic():
        raise ValueError("simulation_relation needs a deterministic Fp")
    cex = simulation_counterexample(Fp, F)
    if cex is not None:
        raise ValueError(f"Fp does not output-simulate F: {cex}")
    rel: dict = {q: set() for q in Fp.V}
    if not F.V0:
        return {q: frozenset() for q in Fp.V}
    start = (frozenset(F.V0), next(iter(Fp.V0)))
    seen = {start}
    queue = deque([start])
    while queue:
        S, q = queue.popleft()
        rel[q].add(S)
        for y in _sorted(F.Y):
            S2 = F.post(S, y)
            if S2:
                q2 = next(iter(Fp.succ(q, y)))
                if (S2, q2) not in seen:
                    seen.add((S2, q2))
                    queue.append((S2, q2))
    return {q: frozenset(v) for q, v in rel.items()}


def strings_upto(Y: Iterable, n: int) -> Iterator[tuple]:
    """All strings over Y of length <= n (shortlex order)."""
    Ys = _sorted(Y)
    for L in range(n + 1):
        yield from itertools.product(Ys, repeat=L)


# ---------------------------------------------------------------------------
# random generators
# ---------------------------------------------------------------------------

def _rng(seed=None, rng=None) -> random.Random:
    if rng is not None:
        return rng
    return random.Random(seed)


def _random_colours(rng: random.Random, C: Sequence, p_multi: float, max_colours: int) -> frozenset:
    if len(C) >= 2 and max_colours >= 2 and rng.random() < p_multi:
        k = rng.randint(2, min(max_colours, len(C)))
        return frozenset(rng.sample(list(C), k))
    return frozenset([rng.choice(list(C))])


def random_filter(
    n_states: int,
    observations: Sequence = ("a", "b"),
    colours: Sequence = ("r", "g", "b"),
    *,
    p_edge: float = 0.4,
    p_branch: float = 0.3,
    n_initial: int = 1,
    p_multi: float = 0.3,
    max_colours: int = 2,
    deterministic: bool = False,
    seed: Optional[int] = None,
    rng: Optional[random.Random] = None,
    trim: bool = True,
) -> Filter:
    """A random filter on states 0..n_states-1.

    A random spanning arborescence from state 0 makes (almost) every state
    reachable; then each (state, observation) slot receives an extra edge with
    probability ``p_edge`` and, if nondeterministic, each defined slot receives an
    additional target with probability ``p_branch``.  Each vertex gets a single
    colour, or with probability ``p_multi`` a set of 2..max_colours colours.
    Nondeterministic filters get ``n_initial`` initial states (always including 0).
    """
    r = _rng(seed, rng)
    n = n_states
    Ys = list(observations)
    succ: dict = {(u, y): set() for u in range(n) for y in Ys}
    for i in range(1, n):
        if deterministic:
            free = [(u, y) for u in range(i) for y in Ys if not succ[(u, y)]]
            if not free:
                continue
            u, y = r.choice(free)
        else:
            u, y = r.randrange(i), r.choice(Ys)
        succ[(u, y)].add(i)
    for (u, y), t in succ.items():
        if not t and r.random() < p_edge:
            t.add(r.randrange(n))
        if not deterministic and t and r.random() < p_branch:
            t.add(r.randrange(n))
    init = {0}
    if not deterministic:
        others = list(range(1, n))
        r.shuffle(others)
        init |= set(others[: max(0, min(n, n_initial) - 1)])
    trans = [(u, y, v) for (u, y), t in succ.items() for v in t]
    cmap = {v: _random_colours(r, list(colours), p_multi, max_colours) for v in range(n)}
    F = Filter.from_transitions(trans, init, cmap, states=range(n), observations=Ys,
                                colour_set=colours)
    return F.trim() if trim else F


def random_deterministic_filter(n_states: int, observations: Sequence = ("a", "b"),
                                colours: Sequence = ("r", "g", "b"), **kw) -> Filter:
    """Shorthand for ``random_filter(..., deterministic=True)``."""
    return random_filter(n_states, observations, colours, deterministic=True, **kw)
