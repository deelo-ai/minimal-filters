"""Exact minimum DETERMINISTIC output-simulating filters (problems PFDM / PFDM-DEC of
Zhang & Shell, arXiv:2107.07111v2) for small inputs.

Given any filter F (nondeterministic, multi-output, several initial states), find a
deterministic F' with the fewest states such that F' output-simulates F.

Reduction used by every solver here (all steps are exact):
  1. D := determinize(F) (power set, subset output = union of colours).  For every F':
     F' output-simulates F  <=>  F' output-simulates D, because L_I(D) = L_I(F) and
     C(D, s) = C(F, s) for all s.
  2. W.l.o.g. F' is single-output (shrinking a nonempty c'(q) keeps (ii)) and only the
     part of F' reached by strings of L_I(F) matters.
  3. Deterministic F' (initial q0) works iff the relation
         R = {(V_F(s), V_F'(s)) : s in L_I(F)}
     satisfies: (d,q) in R and d --y--> d' in D  =>  q has a y-successor q'; and for
     each q the colour sets {c_D(d) : (d,q) in R} have a common element.

Solvers
  * ``min_det(F)`` / ``sat_min_det(F)``  SAT (pysat).  Default strategy "meet": descend
    from the heuristic upper bound with an incremental clique-symmetry encoding, then
    ascend from the clique lower bound with a BFS-symmetry encoding until the bounds
    meet.  Also "descend" / "ascend" with either encoding.  With ``time_limit`` the
    result may be returned with optimal=False and proven bounds.
  * ``min_det(F, method="backtrack")`` exhaustive backtracking that builds F' lazily and
    computes subset states of F on the fly (does NOT call ``determinize``) -- an
    independent cross-check.
  * ``brute_force_min_det(F, k_max)``  enumerates every complete deterministic transition
    table on k <= k_max states (tiny instances only) -- a naive cross-check.
  * ``decide(F, k)``                  the decision problem PFDM-DEC.

Preprocessing (SAT only): D-states whose whole future carries every colour impose no
constraint once F' is complete, and are deleted (``unconstrained_states``); witnesses
are completed by self-loops afterwards.  Every witness returned by any solver is
re-checked against the ORIGINAL F with the exact product checker.

Bounds
  * lower bound: a clique of pairwise *incompatible* D-states (d1, d2 incompatible iff
    some string s is defined from both and c(d1.s) and c(d2.s) are disjoint).  Such
    states can never share an F' state, so any clique size is a valid lower bound.
    (With multi-output vertices compatibility is NOT transitive and not even
    "pairwise => jointly", so this is only a bound; the solvers are exact regardless.)
  * upper bound: the better of (a) one colour per D-state + Moore minimisation
    (partition refinement, "undefined" = distinguished sink) and (b) a greedy
    merge-and-fold quotient of D.

Limits: PFDM is NP-hard already for deterministic inputs, and the SAT proofs of
"no solution with k states" grow exponentially when the clique bound is far from the
optimum (dense multi-colour random instances with |det F| ~ 30-60 can take hours).
Structured instances whose clique bound is tight are solved instantly.
"""

from __future__ import annotations

import itertools
import sys
import time
from collections import deque
from dataclasses import dataclass, field
from typing import Optional

from filters import Filter, determinize, simulation_counterexample, sort_key

__all__ = [
    "DetIndex",
    "MinResult",
    "index_determinized",
    "incompatibility",
    "max_clique",
    "moore_upper_bound",
    "greedy_merge_upper_bound",
    "best_upper_bound",
    "moore_minimal_size",
    "min_det",
    "decide",
    "sat_min_det",
    "backtrack_min_det",
    "brute_force_min_det",
    "lower_bound_clique",
    "SatEncoding",
    "BudgetExceeded",
    "SatEncodingBFS",
    "unconstrained_states",
]


# ---------------------------------------------------------------------------
# integer-indexed determinisation
# ---------------------------------------------------------------------------

@dataclass
class DetIndex:
    """D = determinize(F) with integer states 0..n-1 (BFS order, 0 = initial)."""
    F: Filter
    D: Filter
    states: list          # index -> D-state (a frozenset of F-states)
    symbols: list         # observations that label some D-transition (sorted)
    delta: list           # delta[d][a] = successor index, or -1 if undefined
    colours: list         # colours occurring in D (sorted)
    out: list             # out[d] = bitmask over ``colours`` of c_D(d)

    @property
    def n(self) -> int:
        return len(self.states)

    def colour_set(self, d: int) -> frozenset:
        return frozenset(self.colours[o] for o in range(len(self.colours)) if self.out[d] >> o & 1)


def index_determinized(F: Filter) -> DetIndex:
    D = determinize(F)
    if D.n == 0:
        return DetIndex(F, D, [], [], [], [], [])
    Dr, mp = D.relabel()
    inv = {i: S for S, i in mp.items()}
    n = D.n
    states = [inv[i] for i in range(n)]
    used = set()
    for ys in Dr.tau.values():
        used |= ys
    symbols = sorted(used, key=sort_key)
    sidx = {y: a for a, y in enumerate(symbols)}
    delta = [[-1] * len(symbols) for _ in range(n)]
    for (u, v), ys in Dr.tau.items():
        for y in ys:
            delta[u][sidx[y]] = v
    colours = sorted(set().union(*(Dr.c[i] for i in range(n))), key=sort_key)
    cidx = {o: i for i, o in enumerate(colours)}
    out = []
    for i in range(n):
        m = 0
        for o in Dr.c[i]:
            m |= 1 << cidx[o]
        out.append(m)
    return DetIndex(F, D, states, symbols, delta, colours, out)


# ---------------------------------------------------------------------------
# incompatibility graph, cliques, Moore upper bound
# ---------------------------------------------------------------------------

def incompatibility(idx: DetIndex) -> list:
    """adj[d] = bitmask of D-states incompatible with d.

    d1 ~/~ d2 iff there is a string s defined from both with c(d1.s) & c(d2.s) = {}.
    Computed as a least fixpoint: start from colour-disjoint pairs and propagate
    backwards along equal observations.
    """
    n = idx.n
    A = len(idx.symbols)
    pred = [[[] for _ in range(n)] for _ in range(A)]
    for d in range(n):
        for a, e in enumerate(idx.delta[d]):
            if e >= 0:
                pred[a][e].append(d)
    adj = [0] * n
    queue: deque = deque()
    out = idx.out
    for i in range(n):
        oi = out[i]
        for j in range(i + 1, n):
            if oi & out[j] == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                queue.append((i, j))
    while queue:
        e1, e2 = queue.popleft()
        for a in range(A):
            p1 = pred[a][e1]
            if not p1:
                continue
            p2 = pred[a][e2]
            for d1 in p1:
                for d2 in p2:
                    if d1 != d2 and not (adj[d1] >> d2) & 1:
                        adj[d1] |= 1 << d2
                        adj[d2] |= 1 << d1
                        queue.append((d1, d2))
    return adj


class _Budget(Exception):
    pass


class BudgetExceeded(RuntimeError):
    """Raised by the exhaustive solvers when their node budget runs out.
    ``proven_lb`` is the best lower bound established before giving up."""

    def __init__(self, msg: str, proven_lb: int):
        super().__init__(msg)
        self.proven_lb = proven_lb


def _greedy_clique(adj: list, order: list) -> list:
    clique: list = []
    cand = -1  # all ones
    for v in order:
        if (cand >> v) & 1:
            clique.append(v)
            cand &= adj[v]
    return clique


def max_clique(adj: list, node_limit: int = 20000, must_contain: Optional[int] = None) -> tuple[list, bool]:
    """Branch-and-bound maximum clique (greedy-colouring bound) on bitset adjacency.

    Returns (clique, proven_optimal).  With ``must_contain`` = v, searches only
    cliques containing v.  The returned list is always a genuine clique.
    """
    n = len(adj)
    if n == 0:
        return [], True
    full = (1 << n) - 1
    if must_contain is not None:
        base = [must_contain]
        P0 = adj[must_contain] & full
    else:
        base = []
        P0 = full
    deg = [bin(adj[v] & P0).count("1") for v in range(n)]
    order = sorted((v for v in range(n) if (P0 >> v) & 1), key=lambda v: (-deg[v], v))
    best = base + _greedy_clique(adj, order)
    nodes = 0

    def colour_sort(P: int) -> list:
        res = []
        colour = 0
        U = P
        while U:
            colour += 1
            Q = U
            while Q:
                low = Q & -Q
                v = low.bit_length() - 1
                Q &= ~adj[v] & ~low
                U &= ~low
                res.append((v, colour))
        return res

    def expand(R: list, P: int) -> None:
        nonlocal best, nodes
        nodes += 1
        if nodes > node_limit:
            raise _Budget
        for v, b in reversed(colour_sort(P)):
            if len(R) + b <= len(best):
                return
            R.append(v)
            NP = P & adj[v]
            if NP:
                expand(R, NP)
            elif len(R) > len(best):
                best = list(R)
            R.pop()
            P &= ~(1 << v)

    try:
        expand(list(base), P0)
        proven = True
    except (_Budget, RecursionError):
        proven = False
    return best, proven


def _check_clique(adj: list, clique: list) -> None:
    for i, u in enumerate(clique):
        for v in clique[i + 1:]:
            if not (adj[u] >> v) & 1:
                raise AssertionError("not a clique")


def lower_bound_clique(F: Filter, node_limit: int = 20000) -> tuple[int, list]:
    """(size, list of D-states) of a clique of pairwise incompatible D-states."""
    idx = index_determinized(F)
    if idx.n == 0:
        return 1, []
    adj = incompatibility(idx)
    cl, _ = max_clique(adj, node_limit)
    return max(1, len(cl)), [idx.states[d] for d in cl]


def _moore_refine(n: int, A: int, delta: list, block: list) -> list:
    while True:
        sigs = {}
        new = []
        for d in range(n):
            sig = (block[d],) + tuple(block[e] if e >= 0 else -1 for e in delta[d])
            new.append(sigs.setdefault(sig, len(sigs)))
        if len(sigs) == len(set(block)):
            return new
        block = new


def moore_upper_bound(idx: DetIndex) -> Filter:
    """A valid deterministic F' (hence an upper bound): pick one colour per D-state
    (the globally most frequent colour available), then Moore-minimise."""
    F = idx.F
    n = idx.n
    if n == 0:
        return _trivial_witness(F)
    nc = len(idx.colours)
    freq = [sum(1 for m in idx.out if (m >> o) & 1) for o in range(nc)]
    choice = []
    for d in range(n):
        opts = [o for o in range(nc) if (idx.out[d] >> o) & 1]
        choice.append(max(opts, key=lambda o: (freq[o], -o)))
    block = _moore_refine(n, len(idx.symbols), idx.delta, choice)
    trans = set()
    col = {}
    for d in range(n):
        col[block[d]] = {idx.colours[choice[d]]}
        for a, e in enumerate(idx.delta[d]):
            if e >= 0:
                trans.add((block[d], idx.symbols[a], block[e]))
    W = Filter.from_transitions(sorted(trans, key=sort_key), [block[0]], col,
                                states=set(block), observations=F.Y, colour_set=F.C)
    return W.relabel()[0]


def greedy_merge_upper_bound(idx: DetIndex, tries: int = 3, seed: int = 0) -> Filter:
    """A valid deterministic F' obtained as a QUOTIENT of D: first-fit merging of
    D-states with union-find "merge-and-fold" closure (if two states are merged, so
    are their successors under each observation) and a nonempty common colour per
    block.  Every block-level transition is then deterministic, so the quotient
    output-simulates D.  Several orders are tried; the smallest quotient is returned."""
    import random as _random
    F = idx.F
    n, A = idx.n, len(idx.symbols)
    if n == 0:
        return _trivial_witness(F)
    rng = _random.Random(seed)
    best = None
    for attempt in range(max(1, tries)):
        order = list(range(n))
        if attempt == 1:
            order.reverse()
        elif attempt >= 2:
            rng.shuffle(order)
        parent = list(range(n))
        mask = list(idx.out)
        succ = [list(row) for row in idx.delta]
        undo: list = []

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        def merge(a, b) -> bool:
            stack = [(a, b)]
            while stack:
                u, v = stack.pop()
                ru, rv = find(u), find(v)
                if ru == rv:
                    continue
                m = mask[ru] & mask[rv]
                if m == 0:
                    return False
                undo.append((parent, rv, parent[rv]))
                parent[rv] = ru
                undo.append((mask, ru, mask[ru]))
                mask[ru] = m
                rowu, rowv = succ[ru], succ[rv]
                for s in range(A):
                    su, sv = rowu[s], rowv[s]
                    if su < 0:
                        if sv >= 0:
                            undo.append((rowu, s, su))
                            rowu[s] = sv
                    elif sv >= 0:
                        stack.append((su, sv))
            return True

        reps: list = []
        for d in order:
            if any(find(d) == find(r) for r in reps):
                continue
            placed = False
            for r in reps:
                mark = len(undo)
                if merge(r, d):
                    placed = True
                    break
                while len(undo) > mark:
                    arr, i, old = undo.pop()
                    arr[i] = old
            if not placed:
                reps.append(d)
            undo.clear()
        roots = sorted({find(d) for d in range(n)})
        bid = {r: i for i, r in enumerate(roots)}
        trans = set()
        col = {}
        for d in range(n):
            b = bid[find(d)]
            m = mask[find(d)]
            col[b] = {idx.colours[(m & -m).bit_length() - 1]}
            for a, e in enumerate(idx.delta[d]):
                if e >= 0:
                    trans.add((b, idx.symbols[a], bid[find(e)]))
        W = Filter.from_transitions(sorted(trans, key=sort_key), [bid[find(0)]], col,
                                    states=set(bid.values()), observations=F.Y, colour_set=F.C)
        W = W.relabel()[0]
        if best is None or W.n < best.n:
            best = W
    return best


def best_upper_bound(idx: DetIndex, lb: int = 1) -> Filter:
    """The smaller of the Moore and greedy-merge upper bounds (the greedy quotient,
    O(n^2) merge attempts, is skipped when Moore already meets the lower bound lb)."""
    a = moore_upper_bound(idx)
    if a.n <= lb:
        return a
    b = greedy_merge_upper_bound(idx, tries=3 if idx.n <= 500 else 1)
    return b if b.n < a.n else a


def moore_minimal_size(F: Filter) -> int:
    """Number of states of the Moore-minimal machine of a deterministic SINGLE-OUTPUT F
    (partition refinement on the reachable part; undefined transitions = distinguished sink)."""
    if not F.is_deterministic() or not F.is_single_output():
        raise ValueError("moore_minimal_size needs a deterministic single-output filter")
    idx = index_determinized(F)
    block = [idx.out[d] for d in range(idx.n)]
    return len(set(_moore_refine(idx.n, len(idx.symbols), idx.delta, block)))


def _trivial_witness(F: Filter) -> Filter:
    """One-state deterministic filter without transitions (used when L_I(F) is empty)."""
    colour = sorted(F.C, key=sort_key)[0] if F.C else "⊥"
    C = F.C if F.C else {colour}
    return Filter(V={0}, V0={0}, Y=F.Y, tau={}, C=C, c={0: {colour}})


# ---------------------------------------------------------------------------
# results
# ---------------------------------------------------------------------------

@dataclass
class MinResult:
    """Outcome of a minimisation.

    size         number of states of ``witness``; the exact minimum iff ``optimal``
    witness      a deterministic filter output-simulating F (always re-checked with
                 simulation_counterexample against the ORIGINAL F)
    lower_bound  clique lower bound (pairwise incompatible D-states)
    upper_bound  heuristic upper bound (best of Moore / greedy merge, before SAT)
    det_size     number of states of determinize(F)
    method       solver used
    log          list of (k, "SAT"/"UNSAT"/"UNKNOWN", seconds) for SAT queries
    clique       the D-states (frozensets of F-states) of the lower-bound clique
    optimal      True iff ``size`` is proven minimum (False only if a budget ran out)
    proven_lb    best proven lower bound (== size when optimal)
    removed      number of unconstrained D-states removed before encoding
    """
    size: int
    witness: Filter
    lower_bound: int
    upper_bound: int
    det_size: int
    method: str
    log: list = field(default_factory=list)
    clique: list = field(default_factory=list)
    seconds: float = 0.0
    optimal: bool = True
    proven_lb: int = 0
    removed: int = 0

    def __post_init__(self) -> None:
        if self.optimal and not self.proven_lb:
            self.proven_lb = self.size

    def summary(self) -> str:
        head = (f"min deterministic size = {self.size}" if self.optimal else
                f"NOT PROVEN: {self.proven_lb} <= min <= {self.size}")
        return (f"{head}  (|det(F)| = {self.det_size}, clique lb = {self.lower_bound}, "
                f"heuristic ub = {self.upper_bound}, method = {self.method}, {self.seconds:.2f}s)")

    def __repr__(self) -> str:
        return f"<MinResult {self.summary()}>"


def _verify(Fp: Filter, F: Filter) -> None:
    if not Fp.is_deterministic():
        raise AssertionError("internal error: witness is not deterministic")
    cex = simulation_counterexample(Fp, F)
    if cex is not None:
        raise AssertionError(f"internal error: witness does not output-simulate F: {cex}")


# ---------------------------------------------------------------------------
# SAT encoding
# ---------------------------------------------------------------------------

class SatEncoding:
    """CNF whose models (under assumptions selecting k <= K) are deterministic
    filters with <= k states output-simulating D = determinize(F).

    Variables (labels q in 0..K-1, D-states d, symbols a, colours o):
      x[d,q]    "(d, q) is in the simulation relation" (an over-approximation of R)
      t[q,a,q'] "F' has transition q --a--> q'"
      z[q,o]    "q has colour o"
      init[q]   "q is the initial state" (only if the initial label is not fixed)
      act[q]    "label q may be used" (assumed false for q >= k)
    Clauses:
      start      x[d0, q0]  (q0 = 0 if d0 is in the symmetry clique, else via init[])
      closure    x[d,q] -> OR_q' t[q,a,q']          for each d --a--> e in D
                 x[d,q] & t[q,a,q'] -> x[e,q']
      det (opt.) at most one q' per (q, a)           [not needed for soundness]
      colours    OR_o z[q,o];   x[d,q] -> not z[q,o]  for o not in c_D(d)
      activation x[d,q] -> act[q]
      redundant  OR_q x[d,q]  (every D-state is reached);  not(x[d1,q] & x[d2,q]) for
                 incompatible d1, d2 (both are implied by the clauses above)
      symmetry   x[clique_i, i] for a clique of pairwise incompatible D-states
                 (sound: any solution can be relabelled so that clique_i relates to i)
    Soundness: from a model, the deterministic F' that follows (any) true t-literals
    from q0 has least relation contained in x, so it satisfies language inclusion
    (closure) and output consistency (colours).  Completeness: a valid F' with <= k
    states, relabelled for the clique, gives a model with x = R.
    """

    def __init__(self, idx: DetIndex, K: int, clique: Optional[list] = None,
                 adj: Optional[list] = None, solver: str = "cadical195",
                 amo: bool = True, redundant: bool = True,
                 max_redundant_clauses: int = 3_000_000):
        try:
            from pysat.solvers import Solver
            from pysat.card import CardEnc, EncType
        except ImportError as e:  # pragma: no cover
            raise ImportError("the SAT solver needs python-sat: pip install python-sat") from e
        self.idx = idx
        self.K = K
        n, A, NC = idx.n, len(idx.symbols), len(idx.colours)
        self.n, self.A, self.NC = n, A, NC
        clique = list(clique or [])
        if len(clique) > K:
            raise ValueError("clique larger than K")
        if 0 in clique:
            clique.remove(0)
            clique.insert(0, 0)
            self.init_fixed = True
        else:
            self.init_fixed = False
        self.clique = clique
        # variable numbering
        self._bx = 1
        self._bt = self._bx + n * K
        self._bz = self._bt + K * A * K
        self._bi = self._bz + K * NC
        self._ba = self._bi + K
        top = self._ba + K - 1
        x, t, z, ini, act = self.x, self.t, self.z, self.init, self.act
        cls: list = []
        # start
        if self.init_fixed:
            cls.append([x(0, 0)])
        else:
            cls.append([ini(q) for q in range(K)])
            for q in range(K):
                cls.append([-ini(q), x(0, q)])
                cls.append([-ini(q), act(q)])
        # closure
        for d in range(n):
            for a, e in enumerate(idx.delta[d]):
                if e < 0:
                    continue
                for q in range(K):
                    xd = -x(d, q)
                    cls.append([xd] + [t(q, a, q2) for q2 in range(K)])
                    for q2 in range(K):
                        cls.append([xd, -t(q, a, q2), x(e, q2)])
        # determinism (optional; see class docstring)
        if amo and K > 1:
            for q in range(K):
                for a in range(A):
                    lits = [t(q, a, q2) for q2 in range(K)]
                    if K <= 8:
                        for i in range(K):
                            for j in range(i + 1, K):
                                cls.append([-lits[i], -lits[j]])
                    else:
                        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
                        top = max(top, enc.nv)
                        cls.extend(enc.clauses)
        # colours
        for q in range(K):
            cls.append([z(q, o) for o in range(NC)])
        for d in range(n):
            bad = [o for o in range(NC) if not (idx.out[d] >> o) & 1]
            if bad:
                for q in range(K):
                    for o in bad:
                        cls.append([-x(d, q), -z(q, o)])
        # activation
        for d in range(n):
            for q in range(K):
                cls.append([-x(d, q), act(q)])
        # redundant (implied) clauses
        if redundant:
            for d in range(n):
                cls.append([x(d, q) for q in range(K)])
            if adj is not None:
                pairs = [(d1, d2) for d1 in range(n) for d2 in range(d1 + 1, n) if (adj[d1] >> d2) & 1]
                if len(pairs) * K <= max_redundant_clauses:
                    for d1, d2 in pairs:
                        for q in range(K):
                            cls.append([-x(d1, q), -x(d2, q)])
        # symmetry breaking with the clique
        for i, d in enumerate(clique):
            cls.append([x(d, i)])
        self.num_vars = top
        self.num_clauses = len(cls)
        self.solver = Solver(name=solver, bootstrap_with=cls)

    # variable maps
    def x(self, d: int, q: int) -> int:
        return self._bx + d * self.K + q

    def t(self, q: int, a: int, q2: int) -> int:
        return self._bt + (q * self.A + a) * self.K + q2

    def z(self, q: int, o: int) -> int:
        return self._bz + q * self.NC + o

    def init(self, q: int) -> int:
        return self._bi + q

    def act(self, q: int) -> int:
        return self._ba + q

    def solve(self, k: int, conf_budget: Optional[int] = None) -> Optional[bool]:
        """Is there a solution using labels 0..k-1 only?  (None = budget exhausted.)"""
        if k < len(self.clique):
            return False
        assumptions = [-self.act(q) for q in range(k, self.K)]
        if conf_budget is None:
            return self.solver.solve(assumptions=assumptions)
        self.solver.conf_budget(conf_budget)
        return self.solver.solve_limited(assumptions=assumptions)

    def extract(self) -> Filter:
        model = self.solver.get_model()
        val = bytearray(len(model) + 2)
        for lit in model:
            if lit > 0 and lit < len(val):
                val[lit] = 1
        idx, K = self.idx, self.K
        if self.init_fixed:
            q0 = 0
        else:
            q0 = next(q for q in range(K) if val[self.init(q)])
        trans: dict = {}
        rel: dict = {}
        start = (0, q0)
        seen = {start}
        queue = deque([start])
        while queue:
            d, q = queue.popleft()
            if not val[self.x(d, q)]:
                raise AssertionError("internal error: relation not closed in model")
            rel.setdefault(q, []).append(d)
            for a, e in enumerate(idx.delta[d]):
                if e < 0:
                    continue
                if (q, a) not in trans:
                    trans[(q, a)] = next(q2 for q2 in range(K) if val[self.t(q, a, q2)])
                q2 = trans[(q, a)]
                if (e, q2) not in seen:
                    seen.add((e, q2))
                    queue.append((e, q2))
        colours = {}
        for q, ds in rel.items():
            o = next(o for o in range(self.NC) if val[self.z(q, o)])
            if any(not (idx.out[d] >> o) & 1 for d in ds):
                raise AssertionError("internal error: colour clause violated in model")
            colours[q] = {idx.colours[o]}
        tr = [(q, idx.symbols[a], q2) for (q, a), q2 in trans.items()]
        F = idx.F
        W = Filter.from_transitions(tr, [q0], colours, states=set(rel), observations=F.Y, colour_set=F.C)
        return W.relabel()[0]

    def close(self) -> None:
        self.solver.delete()


class SatEncodingBFS:
    """CNF for "a COMPLETE deterministic F' with EXACTLY k states, all reachable,
    numbered in BFS order, output-simulates D".

    Same relation/colour clauses as :class:`SatEncoding` (initial label 0), plus the
    BFS-based symmetry-breaking predicates of Ulyantsev, Zakirzyanov & Shalyto
    (LATA 2015) over the complete transition structure y[q,a,q'] (exactly one q'
    per (q, a)):
      tt[i,j] <-> OR_a y[i,a,j]                         (i < j)
      p[j,i]  <-> tt[i,j] & AND_{i'<i} not tt[i',j]      (BFS parent of j is i)
      OR_{i<j} p[j,i]                                   (every j >= 1 has a parent)
      p[j,i] -> not p[j+1,i'] for i' < i                (parents non-decreasing)
      m[i,a,j] <-> y[i,a,j] & AND_{a'<a} not y[i,a',j]  (least symbol i -> j)
      p[j,i] & p[j+1,i] & m[i,a,j] -> not m[i,a',j+1] for a' < a
    Every complete trim deterministic filter has exactly one such numbering.
    W.l.o.g.-ness: a minimal F' can be completed by self-loops (keeps simulation and
    size) and is trim; and if a solution with m states exists then one with exactly
    k >= m states exists (split a state having >= 2 incoming transitions, or the
    initial state if it has an incoming one -- one of the two always exists in a
    complete filter over a nonempty alphabet), so satisfiability is monotone in k.
    """

    def __init__(self, idx: DetIndex, k: int, adj: Optional[list] = None,
                 solver: str = "cadical195", redundant: bool = True,
                 max_redundant_clauses: int = 3_000_000):
        from pysat.solvers import Solver
        from pysat.card import CardEnc, EncType
        self.idx, self.k = idx, k
        n, A, NC = idx.n, len(idx.symbols), len(idx.colours)
        self.n, self.A, self.NC = n, A, NC
        if A == 0:
            raise ValueError("no transitions: the minimum is 1")
        self._bx = 1
        self._by = self._bx + n * k
        self._bz = self._by + k * A * k
        self._btt = self._bz + k * NC
        self._bp = self._btt + k * k
        self._bm = self._bp + k * k
        top = self._bm + k * A * k - 1
        x, y, z, tt, p, m = self.x, self.y, self.z, self.tt, self.p, self.m
        cls: list = [[x(0, 0)]]
        # complete deterministic transition structure
        for q in range(k):
            for a in range(A):
                lits = [y(q, a, q2) for q2 in range(k)]
                cls.append(lits)
                if k <= 8:
                    for i in range(k):
                        for j in range(i + 1, k):
                            cls.append([-lits[i], -lits[j]])
                elif k > 1:
                    enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
                    top = max(top, enc.nv)
                    cls.extend(enc.clauses)
        # simulation relation closure
        for d in range(n):
            for a, e in enumerate(idx.delta[d]):
                if e < 0:
                    continue
                for q in range(k):
                    for q2 in range(k):
                        cls.append([-x(d, q), -y(q, a, q2), x(e, q2)])
        # colours
        for q in range(k):
            cls.append([z(q, o) for o in range(NC)])
        for d in range(n):
            bad = [o for o in range(NC) if not (idx.out[d] >> o) & 1]
            for q in range(k):
                for o in bad:
                    cls.append([-x(d, q), -z(q, o)])
        # redundant
        if redundant:
            for d in range(n):
                cls.append([x(d, q) for q in range(k)])
            if adj is not None:
                pairs = [(d1, d2) for d1 in range(n) for d2 in range(d1 + 1, n) if (adj[d1] >> d2) & 1]
                if len(pairs) * k <= max_redundant_clauses:
                    for d1, d2 in pairs:
                        for q in range(k):
                            cls.append([-x(d1, q), -x(d2, q)])
        # BFS symmetry breaking
        for i in range(k):
            for j in range(i + 1, k):
                cls.append([-tt(i, j)] + [y(i, a, j) for a in range(A)])
                for a in range(A):
                    cls.append([-y(i, a, j), tt(i, j)])
        for j in range(1, k):
            cls.append([p(j, i) for i in range(j)])
            for i in range(j):
                cls.append([-p(j, i), tt(i, j)])
                for i2 in range(i):
                    cls.append([-p(j, i), -tt(i2, j)])
                cls.append([p(j, i), -tt(i, j)] + [tt(i2, j) for i2 in range(i)])
        for j in range(1, k - 1):
            for i in range(j):
                for i2 in range(i):
                    cls.append([-p(j, i), -p(j + 1, i2)])
        for i in range(k):
            for j in range(i + 1, k):
                for a in range(A):
                    cls.append([-m(i, a, j), y(i, a, j)])
                    for a2 in range(a):
                        cls.append([-m(i, a, j), -y(i, a2, j)])
                    cls.append([m(i, a, j), -y(i, a, j)] + [y(i, a2, j) for a2 in range(a)])
        for j in range(1, k - 1):
            for i in range(j):
                for a in range(A):
                    for a2 in range(a):
                        cls.append([-p(j, i), -p(j + 1, i), -m(i, a, j), -m(i, a2, j + 1)])
        self.num_vars = top
        self.num_clauses = len(cls)
        self.solver = Solver(name=solver, bootstrap_with=cls)

    def x(self, d, q):
        return self._bx + d * self.k + q

    def y(self, q, a, q2):
        return self._by + (q * self.A + a) * self.k + q2

    def z(self, q, o):
        return self._bz + q * self.NC + o

    def tt(self, i, j):
        return self._btt + i * self.k + j

    def p(self, j, i):
        return self._bp + j * self.k + i

    def m(self, i, a, j):
        return self._bm + (i * self.A + a) * self.k + j

    def solve(self, conf_budget: Optional[int] = None) -> Optional[bool]:
        if conf_budget is None:
            return self.solver.solve()
        self.solver.conf_budget(conf_budget)
        return self.solver.solve_limited()

    def extract(self) -> Filter:
        model = self.solver.get_model()
        val = bytearray(max(abs(l) for l in model) + 2)
        for lit in model:
            if lit > 0:
                val[lit] = 1
        idx, k = self.idx, self.k
        trans: dict = {}
        rel: dict = {}
        seen = {(0, 0)}
        queue = deque([(0, 0)])
        while queue:
            d, q = queue.popleft()
            if not val[self.x(d, q)]:
                raise AssertionError("internal error: relation not closed in model")
            rel.setdefault(q, []).append(d)
            for a, e in enumerate(idx.delta[d]):
                if e < 0:
                    continue
                if (q, a) not in trans:
                    trans[(q, a)] = next(q2 for q2 in range(k) if val[self.y(q, a, q2)])
                q2 = trans[(q, a)]
                if (e, q2) not in seen:
                    seen.add((e, q2))
                    queue.append((e, q2))
        colours = {}
        for q, ds in rel.items():
            o = next(o for o in range(self.NC) if val[self.z(q, o)])
            if any(not (idx.out[d] >> o) & 1 for d in ds):
                raise AssertionError("internal error: colour clause violated in model")
            colours[q] = {idx.colours[o]}
        tr = [(q, idx.symbols[a], q2) for (q, a), q2 in trans.items()]
        F = idx.F
        W = Filter.from_transitions(tr, [0], colours, states=set(rel), observations=F.Y, colour_set=F.C)
        return W.relabel()[0]

    def close(self) -> None:
        self.solver.delete()


# ---------------------------------------------------------------------------
# preprocessing: unconstrained D-states
# ---------------------------------------------------------------------------

def unconstrained_states(idx: DetIndex) -> set:
    """D-states d such that EVERY string defined from d (including the empty one)
    leads to a D-state carrying every colour of D (greatest fixpoint).

    Claim: deleting them (i.e. treating transitions into them as undefined) does not
    change the minimum, provided witnesses are completed afterwards.  Proof: a
    solution for D is a solution for the reduced D' (fewer constraints).  Conversely
    let W solve D' and let W+ be W completed by self-loops (same size, deterministic).
    A string s in L_I(D) either stays inside D' -- then W+ follows W's run and
    outputs a legal colour -- or enters an unconstrained state after a prefix u in
    L_I(D'); from there on W+ never crashes and every colour is legal, because the
    set of unconstrained states is closed under successors.
    """
    full = (1 << len(idx.colours)) - 1
    free = {d for d in range(idx.n) if idx.out[d] == full}
    pred: list = [[] for _ in range(idx.n)]
    for d in range(idx.n):
        for e in idx.delta[d]:
            if e >= 0:
                pred[e].append(d)
    queue = deque(d for d in range(idx.n) if d not in free)
    while queue:
        e = queue.popleft()
        for d in pred[e]:
            if d in free:
                free.discard(d)
                queue.append(d)
    return free


def _drop_states(idx: DetIndex, drop: set) -> DetIndex:
    keep = [d for d in range(idx.n) if d not in drop]
    new = {d: i for i, d in enumerate(keep)}
    delta = [[new[e] if e >= 0 and e not in drop else -1 for e in idx.delta[d]] for d in keep]
    return DetIndex(idx.F, idx.D, [idx.states[d] for d in keep], idx.symbols, delta,
                    idx.colours, [idx.out[d] for d in keep])


def _finish(W: Filter, removed: int) -> Filter:
    return W.complete() if removed else W


def _one_state_complete(F: Filter, colour) -> Filter:
    return Filter(V={0}, V0={0}, Y=F.Y, tau={(0, 0): set(F.Y)} if F.Y else {}, C=F.C, c={0: {colour}})


# ---------------------------------------------------------------------------
# top-level SAT minimiser and decision procedure
# ---------------------------------------------------------------------------

def _bounds(idx: DetIndex, use_clique: bool, clique_node_limit: int):
    adj = incompatibility(idx)
    if use_clique:
        cl, _ = max_clique(adj, clique_node_limit)
        cl0, _ = max_clique(adj, clique_node_limit, must_contain=0)
        if len(cl0) >= len(cl):  # prefer a clique containing d0: fixes the initial label
            cl = cl0
        _check_clique(adj, cl)
    else:
        cl = []
    return adj, cl


def _prepare(F: Filter, reduce: bool):
    """Returns (idx_full, idx_reduced, removed) or a finished MinResult."""
    idx_full = index_determinized(F)
    if idx_full.n == 0:
        return MinResult(1, _trivial_witness(F), 1, 1, 0, "trivial (L_I(F) empty)")
    if not reduce:
        return idx_full, idx_full, 0
    free = unconstrained_states(idx_full)
    if 0 in free:  # every string of L_I(F) may output anything
        W = _one_state_complete(F, idx_full.colours[0])
        _verify(W, F)
        return MinResult(1, W, 1, 1, idx_full.n, "trivial (every string unconstrained)",
                         removed=len(free))
    return idx_full, _drop_states(idx_full, free), len(free)


def _run_budgeted(fn, deadline: Optional[float], chunk: int) -> Optional[bool]:
    """fn(conf_budget) -> True/False/None.  Repeats budgeted calls until the deadline."""
    if deadline is None:
        return fn(None)
    while True:
        if time.perf_counter() > deadline:
            return None
        r = fn(chunk)
        if r is not None:
            return r


def sat_min_det(F: Filter, *, solver: str = "cadical195", strategy: str = "meet",
                symmetry: str = "clique", shortcut: bool = True, use_clique: bool = True,
                amo: bool = True, redundant: bool = True, reduce: bool = True,
                clique_node_limit: int = 20000, verify: bool = True,
                time_limit: Optional[float] = None, chunk_conflicts: int = 20000,
                descend_conflicts: int = 50000) -> MinResult:
    """Minimum deterministic output-simulating filter via SAT.

    strategy  "descend": k = ub-1, then (witness size)-1, ... until UNSAT (only ONE
              unsatisfiable query, at min-1, is needed);  "ascend": k = lb, lb+1, ...
              "meet" (default): descend with the clique encoding while each query
              needs <= ``descend_conflicts`` conflicts (finds small witnesses fast),
              then ascend from the proven lower bound with the BFS encoding (better at
              unsatisfiability proofs) until the bounds meet.  ``symmetry`` is ignored.
    symmetry  "clique": one incremental encoding (assumptions on k) with clique-based
              symmetry breaking;  "bfs": per-k encodings with BFS symmetry breaking.
    shortcut  return the Moore witness without SAT calls when clique lb == Moore ub.
    use_clique=False: no clique (lb = 1, no clique symmetry breaking).
    reduce    delete unconstrained D-states first (see ``unconstrained_states``).
    time_limit seconds (approximate; enforced between conflict-budget chunks).  If it
              runs out, the result has optimal=False and proven bounds.
    """
    t0 = time.perf_counter()
    prep = _prepare(F, reduce)
    if isinstance(prep, MinResult):
        prep.seconds = time.perf_counter() - t0
        return prep
    idx_full, idx, removed = prep
    adj, cl = _bounds(idx, use_clique, clique_node_limit)
    lb = max(1, len(cl))
    ubW = _finish(best_upper_bound(idx, lb), removed)
    if verify:
        _verify(ubW, F)
    ub = ubW.n
    if lb > ub:
        raise AssertionError("internal error: lower bound exceeds upper bound")
    clique_states = [idx.states[d] for d in cl]

    def result(W, method, log, optimal=True, proven=0):
        return MinResult(W.n, W, lb, ub, idx_full.n, method, log, clique_states,
                         time.perf_counter() - t0, optimal, proven, removed)

    if (shortcut and lb == ub) or len(idx.symbols) == 0:
        return result(ubW, "bounds (clique lb = heuristic ub)", [])
    deadline = None if time_limit is None else t0 + time_limit
    best, proven_lb, log = ubW, lb, []
    tag = f"sat/{symmetry}/{strategy} ({solver})"

    if strategy == "meet":
        return _meet(F, idx, adj, cl, lb, ub, ubW, removed, result, deadline, solver, amo,
                     redundant, verify, chunk_conflicts, descend_conflicts)
    if symmetry == "clique":
        enc = SatEncoding(idx, ub, clique=cl, adj=adj if redundant else None, solver=solver,
                          amo=amo, redundant=redundant)

        def query(k):
            return _run_budgeted(lambda b: enc.solve(k, b), deadline, chunk_conflicts)

        def witness(k):
            return enc.extract()

        closers = [enc.close]
    elif symmetry == "bfs":
        encs: dict = {}

        def get(k):
            if k not in encs:
                encs[k] = SatEncodingBFS(idx, k, adj=adj if redundant else None, solver=solver,
                                         redundant=redundant)
            return encs[k]

        def query(k):
            e = get(k)
            return _run_budgeted(lambda b: e.solve(b), deadline, chunk_conflicts)

        def witness(k):
            return encs[k].extract()

        closers = [lambda: [e.close() for e in encs.values()]]
    else:
        raise ValueError(f"unknown symmetry {symmetry!r}")

    def record(k, r, t1):
        log.append((k, {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[r],
                    round(time.perf_counter() - t1, 4)))

    try:
        if strategy == "descend":
            k = best.n - 1
            while k >= lb:
                t1 = time.perf_counter()
                r = query(k)
                record(k, r, t1)
                if r is True:
                    W = _finish(witness(k), removed)
                    if verify:
                        _verify(W, F)
                    if W.n > k:
                        raise AssertionError("internal error: witness larger than k")
                    best = W
                    k = best.n - 1
                elif r is False:
                    proven_lb = k + 1
                    break
                else:
                    return result(best, tag + " [budget exhausted]", log, False, proven_lb)
            return result(best, tag, log)
        elif strategy == "ascend":
            for k in range(lb, ub + 1):
                t1 = time.perf_counter()
                r = query(k)
                record(k, r, t1)
                if r is True:
                    W = _finish(witness(k), removed)
                    if verify:
                        _verify(W, F)
                    if W.n != k:
                        raise AssertionError(f"internal error: witness has {W.n} states, expected {k}")
                    return result(W, tag, log)
                if r is None:
                    return result(best, tag + " [budget exhausted]", log, False, proven_lb)
                proven_lb = k + 1
            raise AssertionError("internal error: no solution with ub states")
        else:
            raise ValueError(f"unknown strategy {strategy!r}")
    finally:
        for c in closers:
            c()


def _meet(F, idx, adj, cl, lb, ub, ubW, removed, result, deadline, solver, amo, redundant,
          verify, chunk, descend_conflicts):
    """Strategy "meet" of :func:`sat_min_det`."""
    best, proven_lb, log = ubW, lb, []
    tag = f"sat/meet ({solver})"

    def record(k, r, t1, phase):
        log.append((k, {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[r] + phase,
                    round(time.perf_counter() - t1, 4)))

    # phase 1: descend (clique symmetry, incremental), budgeted per query
    enc = SatEncoding(idx, ub, clique=cl, adj=adj if redundant else None, solver=solver,
                      amo=amo, redundant=redundant)
    try:
        k = best.n - 1
        while k >= proven_lb:
            if deadline is not None and time.perf_counter() > deadline:
                return result(best, tag + " [budget exhausted]", log, False, proven_lb)
            t1 = time.perf_counter()
            r = enc.solve(k, descend_conflicts)
            record(k, r, t1, "/descend")
            if r is True:
                W = _finish(enc.extract(), removed)
                if verify:
                    _verify(W, F)
                best = W
                k = best.n - 1
            elif r is False:
                return result(best, tag, log)  # min > k = best.n - 1
            else:
                break
        if best.n <= proven_lb:
            return result(best, tag, log)
    finally:
        enc.close()
    # phase 2: ascend (BFS symmetry), from the proven lower bound
    for k in range(proven_lb, best.n):
        t1 = time.perf_counter()
        e = SatEncodingBFS(idx, k, adj=adj if redundant else None, solver=solver, redundant=redundant)
        try:
            r = _run_budgeted(lambda b: e.solve(b), deadline, chunk)
            record(k, r, t1, "/ascend")
            if r is True:
                W = _finish(e.extract(), removed)
                if verify:
                    _verify(W, F)
                if W.n != k:
                    raise AssertionError("internal error: ascend witness has wrong size")
                return result(W, tag, log)
            if r is None:
                return result(best, tag + " [budget exhausted]", log, False, proven_lb)
            proven_lb = k + 1
        finally:
            e.close()
    return result(best, tag, log)


def decide(F: Filter, k: int, *, solver: str = "cadical195", time_limit: Optional[float] = None,
           chunk_conflicts: int = 20000) -> tuple[Optional[bool], Optional[Filter]]:
    """PFDM-DEC: is there a deterministic filter with <= k states output-simulating F?

    Returns (answer, witness-or-None); answer is None if the time limit ran out.
    """
    if k < 1:
        return False, None
    prep = _prepare(F, True)
    if isinstance(prep, MinResult):
        return True, prep.witness
    idx_full, idx, removed = prep
    adj, cl = _bounds(idx, True, 20000)
    if k < len(cl):
        return False, None
    ubW = _finish(best_upper_bound(idx, len(cl)), removed)
    if k >= ubW.n:
        _verify(ubW, F)
        return True, ubW
    deadline = None if time_limit is None else time.perf_counter() + time_limit
    enc = SatEncoding(idx, k, clique=cl, adj=adj, solver=solver)
    try:
        res = _run_budgeted(lambda b: enc.solve(k, b), deadline, chunk_conflicts)
        if res:
            W = _finish(enc.extract(), removed)
            _verify(W, F)
            return True, W
        return res, None
    finally:
        enc.close()


# ---------------------------------------------------------------------------
# independent exact backtracking search (lazy subsets, no determinize())
# ---------------------------------------------------------------------------

def _bt_search(F: Filter, k: int, node_limit: Optional[int]) -> Optional[Filter]:
    Ys = F.sorted_observations()
    start = frozenset(F.V0)
    all_colours = frozenset(F.outputs_of(F.V))
    col_memo: dict = {}
    en_memo: dict = {}

    def colours_of(S):
        r = col_memo.get(S)
        if r is None:
            r = col_memo[S] = F.outputs_of(S)
        return r

    def enabled_of(S):
        r = en_memo.get(S)
        if r is None:
            r = []
            for y in Ys:
                S2 = F.post(S, y)
                if S2:
                    r.append((y, S2))
            en_memo[S] = r
        return r

    R: set = set()
    order: list = []
    allowed: list = []        # allowed[q] = colours common to all D-states related to q
    T: dict = {}
    log: list = []
    nodes = 0

    def add_pair(S, q) -> bool:
        if (S, q) in R:
            return True
        new = allowed[q] & colours_of(S)
        if not new:
            return False
        log.append(("A", q, allowed[q]))
        allowed[q] = new
        R.add((S, q))
        order.append((S, q))
        log.append(("R", (S, q)))
        return True

    def undo(mark: int) -> None:
        while len(log) > mark:
            e = log.pop()
            if e[0] == "A":
                allowed[e[1]] = e[2]
            elif e[0] == "R":
                R.discard(e[1])
                order.pop()
            elif e[0] == "T":
                del T[e[1]]
            else:  # "N": a state was created
                allowed.pop()

    def search(i: int, j: int) -> bool:
        nonlocal nodes
        while i < len(order):
            S, q = order[i]
            en = enabled_of(S)
            while j < len(en):
                y, S2 = en[j]
                key = (q, y)
                if key in T:
                    if not add_pair(S2, T[key]):
                        return False
                    j += 1
                    continue
                nodes += 1
                if node_limit is not None and nodes > node_limit:
                    raise _Budget
                m = len(allowed)
                for q2 in list(range(m)) + ([m] if m < k else []):
                    mark = len(log)
                    if q2 == m:
                        allowed.append(all_colours)
                        log.append(("N",))
                    T[key] = q2
                    log.append(("T", key))
                    if add_pair(S2, q2) and search(i, j + 1):
                        return True
                    undo(mark)
                return False
            i += 1
            j = 0
        return True

    allowed.append(all_colours)
    if not add_pair(start, 0):
        return None
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(max(old, 10000))
    try:
        ok = search(0, 0)
    finally:
        sys.setrecursionlimit(old)
    if not ok:
        return None
    states = set(range(len(allowed)))
    col = {q: {sorted(allowed[q], key=sort_key)[0]} for q in states}
    tr = [(q, y, q2) for (q, y), q2 in T.items()]
    W = Filter.from_transitions(tr, [0], col, states=states, observations=F.Y, colour_set=F.C)
    return W.relabel()[0]


def backtrack_min_det(F: Filter, k_max: Optional[int] = None,
                      node_limit: Optional[int] = 2_000_000, verify: bool = True) -> MinResult:
    """Exact minimum by exhaustive backtracking over partial deterministic F'
    (new states are introduced in order, so isomorphic copies are not revisited).
    Independent of the SAT code and of ``determinize``.  Exponential; small inputs."""
    t0 = time.perf_counter()
    if not F.V0:
        W = _trivial_witness(F)
        return MinResult(1, W, 1, 1, 0, "trivial (L_I(F) empty)", seconds=time.perf_counter() - t0)
    if k_max is None:
        k_max = determinize(F).n  # D itself is always a solution
    for k in range(1, k_max + 1):
        try:
            W = _bt_search(F, k, node_limit)
        except _Budget:
            raise BudgetExceeded(f"backtracking node budget exhausted at k={k}", k) from None
        if W is not None:
            if verify:
                _verify(W, F)
            if W.n != k:
                raise AssertionError("internal error: backtracking witness has wrong size")
            return MinResult(k, W, 1, k_max, -1, "backtrack", seconds=time.perf_counter() - t0)
    raise ValueError(f"no deterministic filter with <= {k_max} states found")


# ---------------------------------------------------------------------------
# naive brute force (tiny instances)
# ---------------------------------------------------------------------------

def brute_force_min_det(F: Filter, k_max: int = 3, max_tables: int = 300_000) -> Optional[MinResult]:
    """Enumerate EVERY complete deterministic transition table on k = 1..k_max states
    (initial state 0); a table is feasible iff for each state the colour sets of the
    D-states related to it have a common colour.  Returns None if min > k_max.
    (Completeness w.l.o.g.: adding transitions never breaks output simulation.)"""
    t0 = time.perf_counter()
    idx = index_determinized(F)
    if idx.n == 0:
        return MinResult(1, _trivial_witness(F), 1, 1, 0, "trivial", seconds=0.0)
    n, A = idx.n, len(idx.symbols)
    for k in range(1, k_max + 1):
        if k ** (k * A) > max_tables:
            raise ValueError(f"brute force too large: {k}^({k}*{A}) tables")
        for table in itertools.product(range(k), repeat=k * A):
            inter = [-1] * k
            seen = {(0, 0)}
            stack = [(0, 0)]
            ok = True
            while stack and ok:
                d, q = stack.pop()
                inter[q] &= idx.out[d]
                if inter[q] == 0:
                    ok = False
                    break
                for a in range(A):
                    e = idx.delta[d][a]
                    if e >= 0:
                        p = (e, table[q * A + a])
                        if p not in seen:
                            seen.add(p)
                            stack.append(p)
            if not ok:
                continue
            used = sorted({q for (_, q) in seen})
            needed = {(q, a) for (d, q) in seen for a in range(A) if idx.delta[d][a] >= 0}
            tr = [(q, idx.symbols[a], table[q * A + a]) for (q, a) in sorted(needed)]
            col = {}
            for q in used:
                o = (inter[q] & -inter[q]).bit_length() - 1
                col[q] = {idx.colours[o]}
            W = Filter.from_transitions(tr, [0], col, states=used, observations=F.Y,
                                        colour_set=F.C).trim().relabel()[0]
            _verify(W, F)
            return MinResult(W.n, W, 1, k_max, idx.n, "brute force", seconds=time.perf_counter() - t0)
    return None


# ---------------------------------------------------------------------------
# dispatcher
# ---------------------------------------------------------------------------

def min_det(F: Filter, method: str = "auto", **kw) -> MinResult:
    """Exact minimum deterministic output-simulating filter.

    method: "sat" (default when python-sat is installed), "backtrack", or "auto".
    """
    if method == "auto":
        try:
            import pysat  # noqa: F401
            method = "sat"
        except ImportError:
            method = "backtrack"
    if method == "sat":
        return sat_min_det(F, **kw)
    if method == "backtrack":
        return backtrack_min_det(F, **kw)
    raise ValueError(f"unknown method {method!r}")


def _main(argv=None) -> int:  # pragma: no cover - CLI convenience
    import argparse
    p = argparse.ArgumentParser(description="Exact minimum deterministic output-simulating filter")
    p.add_argument("instance", help="filter as JSON (see Filter.to_json)")
    p.add_argument("--method", default="auto", choices=["auto", "sat", "backtrack"])
    p.add_argument("--dot", action="store_true", help="print the optimal filter as Graphviz")
    a = p.parse_args(argv)
    with open(a.instance) as fh:
        F = Filter.from_json(fh.read())
    r = min_det(F, method=a.method)
    print(r.summary())
    print(r.witness.to_dot() if a.dot else r.witness.pretty())
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(_main())
