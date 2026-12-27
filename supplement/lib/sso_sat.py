"""Determinization-free exact minimization for string single-output (SSO) inputs.

Theorem 6 of research/significance.md: if every reached set of F is monochromatic
(SSO), a deterministic F' output-simulates F iff the reachable part P of the synchronous
product F x F' (pairs (v, q) with v in V_F(s), q = delta'(s)) satisfies
  (i)  (v, q) in P and v has a y-successor  =>  delta'(q, y) is defined, and
  (ii) (v, q) in P  =>  c'(q) is contained in c(v).
The same holds for every input under INTERSECTION semantics (an output must be valid
in every reached vertex); for SSO inputs the two semantics coincide.  So the relation
r(v, q) has |V| * k entries, and "is there an F' with k states" has a CNF of size
polynomial in |F| and k: no subset construction is needed.

Encoding (k states, initial state 0, complete transition structure):
  r(v,0) for v in V0;  r(v,q) & y(q,a,q') -> r(v',q') for every edge v -a-> v';
  OR_c z(q,c);  r(v,q) -> not z(q,c) for c not in c(v);
  exactly one q' with y(q,a,q');
  BFS symmetry breaking of Ulyantsev, Zakirzyanov & Shalyto (LATA 2015), as in
  minimize.SatEncodingBFS;
  redundant: r(u,q) -> not r(v,q) for every pair (u, v) in Bad, where Bad is the least
  set of vertex pairs containing the colour-disjoint pairs and closed backwards under
  equal observations.  A clique of Bad (a "vertex fooling set") is a lower bound on the
  minimum under intersection semantics, hence for SSO inputs; the search starts there.

For non-SSO inputs the result is the minimum under intersection semantics, an UPPER
bound for the union-semantics minimum of Zhang & Shell (the witness is still verified
with filters.output_simulates).
"""
from __future__ import annotations

import time
from collections import deque

from filters import Filter, output_simulates
from minimize import max_clique


def bad_pairs(F: Filter, vs: list, vid: dict, syms: list) -> list:
    """adj[i] = bitmask of vertices j with (i, j) in Bad (symmetric, irreflexive)."""
    n = len(vs)
    pred = {}
    for v in vs:
        for a in syms:
            for w in F.succ(v, a):
                pred.setdefault((vid[w], a), []).append(vid[v])
    adj = [0] * n
    queue = deque()
    for i in range(n):
        for j in range(i + 1, n):
            if not (F.c[vs[i]] & F.c[vs[j]]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                queue.append((i, j))
    while queue:
        i, j = queue.popleft()
        for a in syms:
            for p in pred.get((i, a), ()):
                for q in pred.get((j, a), ()):
                    if p != q and not (adj[p] >> q) & 1:
                        adj[p] |= 1 << q
                        adj[q] |= 1 << p
                        queue.append((p, q))
    return adj


class _Enc:
    def __init__(self, F, vs, vid, syms, cols, k, bad):
        from pysat.card import CardEnc, EncType
        from pysat.solvers import Solver
        n, A, NC = len(vs), len(syms), len(cols)
        self.n, self.A, self.NC, self.k = n, A, NC, k
        self._br = 1
        self._by = self._br + n * k
        self._bz = self._by + k * A * k
        self._bt = self._bz + k * NC
        self._bp = self._bt + k * k
        self._bm = self._bp + k * k
        top = self._bm + k * A * k - 1
        r, y, z, tt, p, m = self.r, self.y, self.z, self.tt, self.p, self.m
        cls = [[r(vid[v], 0)] for v in F.V0]
        for q in range(k):
            for a in range(A):
                lits = [y(q, a, q2) for q2 in range(k)]
                cls.append(lits)
                if k <= 8:
                    cls += [[-lits[i], -lits[j]] for i in range(k) for j in range(i + 1, k)]
                elif k > 1:
                    enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
                    top = max(top, enc.nv)
                    cls += enc.clauses
        for v in vs:
            i = vid[v]
            for a, sym in enumerate(syms):
                for w in F.succ(v, sym):
                    j = vid[w]
                    for q in range(k):
                        for q2 in range(k):
                            cls.append([-r(i, q), -y(q, a, q2), r(j, q2)])
        colix = {c: o for o, c in enumerate(cols)}
        for q in range(k):
            cls.append([z(q, o) for o in range(NC)])
        for v in vs:
            badc = [o for c, o in colix.items() if c not in F.c[v]]
            for q in range(k):
                cls += [[-r(vid[v], q), -z(q, o)] for o in badc]
        for i in range(n):
            cls.append([r(i, q) for q in range(k)])
            for j in range(i + 1, n):
                if (bad[i] >> j) & 1:
                    cls += [[-r(i, q), -r(j, q)] for q in range(k)]
        for i in range(k):
            for j in range(i + 1, k):
                cls.append([-tt(i, j)] + [y(i, a, j) for a in range(A)])
                cls += [[-y(i, a, j), tt(i, j)] for a in range(A)]
        for j in range(1, k):
            cls.append([p(j, i) for i in range(j)])
            for i in range(j):
                cls.append([-p(j, i), tt(i, j)])
                cls += [[-p(j, i), -tt(i2, j)] for i2 in range(i)]
                cls.append([p(j, i), -tt(i, j)] + [tt(i2, j) for i2 in range(i)])
        for j in range(1, k - 1):
            for i in range(j):
                cls += [[-p(j, i), -p(j + 1, i2)] for i2 in range(i)]
        for i in range(k):
            for j in range(i + 1, k):
                for a in range(A):
                    cls.append([-m(i, a, j), y(i, a, j)])
                    cls += [[-m(i, a, j), -y(i, a2, j)] for a2 in range(a)]
                    cls.append([m(i, a, j), -y(i, a, j)] + [y(i, a2, j) for a2 in range(a)])
        for j in range(1, k - 1):
            for i in range(j):
                for a in range(A):
                    cls += [[-p(j, i), -p(j + 1, i), -m(i, a, j), -m(i, a2, j + 1)] for a2 in range(a)]
        self.solver = Solver(name="cadical195", bootstrap_with=cls)
        self.num_clauses = len(cls)

    def r(self, i, q):
        return self._br + i * self.k + q

    def y(self, q, a, q2):
        return self._by + (q * self.A + a) * self.k + q2

    def z(self, q, o):
        return self._bz + q * self.NC + o

    def tt(self, i, j):
        return self._bt + i * self.k + j

    def p(self, j, i):
        return self._bp + j * self.k + i

    def m(self, i, a, j):
        return self._bm + (i * self.A + a) * self.k + j


def sso_sat_min(F: Filter, deadline: float | None = None, chunk: int = 2000) -> dict:
    """Exact minimum under intersection semantics (= union semantics for SSO inputs)
    without determinization.  Returns dict(min, lb, clique_lb, witness, seconds); min is
    None if the deadline (a time.perf_counter() value) passed, and lb is then the proven
    bound; clique_lb is the vertex fooling-set bound the search started from.  The input
    must admit a simulator under intersection semantics (always true for SSO inputs);
    otherwise the search only stops at the deadline."""
    t0 = time.perf_counter()
    F = F.trim()
    vs = sorted(F.V, key=repr)
    vid = {v: i for i, v in enumerate(vs)}
    syms = sorted({a for v in vs for a in F.enabled(v)}, key=repr)
    cols = sorted(F.C, key=repr)
    if not F.V0 or not syms:
        common = set(cols)
        for v in vs:
            common &= F.c[v]
        if F.V0 and not common:
            raise ValueError("no simulator exists under intersection semantics")
        W = Filter.from_transitions([], [0], {0: {sorted(common, key=repr)[0] if common else cols[0]}},
                                    states=[0], observations=F.Y, colour_set=F.C)
        return dict(min=1, lb=1, clique_lb=1, witness=W, seconds=time.perf_counter() - t0)
    bad = bad_pairs(F, vs, vid, syms)
    clique, _ = max_clique(bad, 20000)
    lb = max(1, len(clique))
    k = lb
    while True:
        enc = _Enc(F, vs, vid, syms, cols, k, bad)
        res = None
        while res is None:
            if deadline is not None and time.perf_counter() > deadline:
                enc.solver.delete()
                return dict(min=None, lb=k, clique_lb=lb, witness=None, seconds=time.perf_counter() - t0)
            enc.solver.conf_budget(chunk)
            res = enc.solver.solve_limited()
        if res:
            W = _extract(enc, F, vs, vid, syms, cols)
            enc.solver.delete()
            return dict(min=k, lb=k, clique_lb=lb, witness=W, seconds=time.perf_counter() - t0)
        enc.solver.delete()
        k += 1


def _extract(enc, F, vs, vid, syms, cols):
    model = enc.solver.get_model()
    val = set(l for l in model if l > 0)
    k = enc.k
    trans = {(q, a): next(q2 for q2 in range(k) if enc.y(q, a, q2) in val)
             for q in range(k) for a in range(len(syms))}
    colour = {q: cols[next(o for o in range(len(cols)) if enc.z(q, o) in val)] for q in range(k)}
    seen, stack = {0}, [0]
    while stack:
        q = stack.pop()
        for a in range(len(syms)):
            q2 = trans[(q, a)]
            if q2 not in seen:
                seen.add(q2)
                stack.append(q2)
    tr = [(q, syms[a], trans[(q, a)]) for q in seen for a in range(len(syms))]
    return Filter.from_transitions(tr, [0], {q: {colour[q]} for q in seen}, states=seen,
                                   observations=F.Y, colour_set=F.C)


def verify(W: Filter, F: Filter) -> bool:
    """The lab's general checker (union semantics; explores reached sets of F)."""
    return output_simulates(W, F)


def is_sso(F: Filter) -> bool:
    """Polynomial test: every reachable vertex has one colour and no pair of vertices
    with different colours is reachable in the synchronous product F x F."""
    F = F.trim()
    if any(len(F.c[v]) != 1 for v in F.V):
        return False
    start = [(u, v) for u in F.V0 for v in F.V0]
    seen, stack = set(start), list(start)
    syms = F.sorted_observations()
    while stack:
        u, v = stack.pop()
        if F.c[u] != F.c[v]:
            return False
        for a in syms:
            for u2 in F.succ(u, a):
                for v2 in F.succ(v, a):
                    if (u2, v2) not in seen:
                        seen.add((u2, v2))
                        stack.append((u2, v2))
    return True


def product_check(W: Filter, F: Filter) -> bool:
    """Polynomial simulation check of Theorem 6 (exact for SSO inputs, and for every
    input under intersection semantics): explore pairs (v, q) of F x W from V0 x W0."""
    if not W.is_deterministic():
        raise ValueError("W must be deterministic")
    if not F.V0:
        return True
    if len(W.V0) != 1:
        return False
    (q0,) = tuple(W.V0)
    start = [(v, q0) for v in F.V0]
    seen, stack = set(start), list(start)
    while stack:
        v, q = stack.pop()
        if not W.c[q] <= F.c[v]:
            return False
        for a in F.enabled(v):
            nxt = W.succ(q, a)
            if not nxt:
                return False
            (q2,) = tuple(nxt)
            for v2 in F.succ(v, a):
                if (v2, q2) not in seen:
                    seen.add((v2, q2))
                    stack.append((v2, q2))
    return True
