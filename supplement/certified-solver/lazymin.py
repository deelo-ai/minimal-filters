"""LazyMin: counterexample-guided exact minimisation of deterministic output-simulators
for NONDETERMINISTIC combinatorial filters (union semantics of Zhang & Shell, ICRA 2022),
without computing the full subset construction.

Written from scratch for this track; the only import from the repository is the
``Filter`` container (input format) and, in tests, its independent checker.

Notation.  F = (V, V0, Y, tau, C, c).  An *info state* is S = V_F(s) for s in L(F)
(a nonempty reachable subset; stored as a bitmask).  W.l.o.g. the simulator F' is
complete and single-output (see proof.md, Lemma 1), so F' works iff
        for all s in L(F):  out'(delta'(q0, s))  in  C(V_F(s)).            (*)

Algorithm (proof.md, Theorem 1).  Keep a prefix-closed set T of info states (the
"sample").  For k = lb, lb+1, ...: SAT-solve the relaxation P_k(T) = "a complete k-state
F' and a relation r <= T x [k] closed under the T-internal transitions with r(V0,q0),
such that r(S,q) => out'(q) in C(S)".  UNSAT => no k-state simulator exists (proven
lower bound k+1).  SAT => verify the model F' against the WHOLE of F with an on-the-fly
product / antichain search; if it fails, the counterexample's prefix path contains an
info state outside T: add the path to T and re-solve (incrementally).
"""
from __future__ import annotations

import sys
import time
from collections import deque

import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))


# ---------------------------------------------------------------------------
# bitmask representation of a filter
# ---------------------------------------------------------------------------

class BitFilter:
    """Integer-indexed view of a Filter: vertices 0..n-1, observations 0..A-1,
    colours 0..NC-1; sets of vertices and of colours are Python ints (bitmasks)."""

    def __init__(self, F=None, *, n=None, syms=None, colours=None, succ=None, col=None, init=None):
        if F is not None:
            vs = sorted(F.V, key=repr)
            vid = {v: i for i, v in enumerate(vs)}
            syms = sorted(F.Y, key=repr)
            colours = sorted(F.C, key=repr)
            cid = {o: i for i, o in enumerate(colours)}
            n = len(vs)
            succ = [[0] * n for _ in syms]
            for a, y in enumerate(syms):
                for v in vs:
                    m = 0
                    for w in F.succ(v, y):
                        m |= 1 << vid[w]
                    succ[a][vid[v]] = m
            col = []
            for v in vs:
                m = 0
                for o in F.c[v]:
                    m |= 1 << cid[o]
                col.append(m)
            init = 0
            for v in F.V0:
                init |= 1 << vid[v]
            self.vnames = vs
        self.n, self.syms, self.colours = n, list(syms), list(colours)
        self.A, self.NC = len(self.syms), len(self.colours)
        self.succ, self.col, self.init = succ, col, init
        # byte tables: post_a(S) = OR_t tab[a][t][byte_t(S)]
        self._nb = (n + 7) // 8
        self._tab = []
        for a in range(self.A):
            ta = []
            for t in range(self._nb):
                row = [0] * 256
                for b in range(1, 256):
                    low = b & -b
                    i = 8 * t + low.bit_length() - 1
                    row[b] = row[b & (b - 1)] | (succ[a][i] if i < n else 0)
                ta.append(row)
            self._tab.append(ta)
        self._ctab = []
        for t in range(self._nb):
            row = [0] * 256
            for b in range(1, 256):
                low = b & -b
                i = 8 * t + low.bit_length() - 1
                row[b] = row[b & (b - 1)] | (col[i] if i < n else 0)
            self._ctab.append(row)

    def post(self, S: int, a: int) -> int:
        r = 0
        ta = self._tab[a]
        t = 0
        while S:
            b = S & 255
            if b:
                r |= ta[t][b]
            S >>= 8
            t += 1
        return r

    def C(self, S: int) -> int:
        r = 0
        t = 0
        while S:
            b = S & 255
            if b:
                r |= self._ctab[t][b]
            S >>= 8
            t += 1
        return r


class InfoRegistry:
    """Lazily discovered info states with memoised successor table."""

    def __init__(self, bf: BitFilter):
        self.bf = bf
        self.id = {}
        self.sets = []
        self.cmask = []
        self.delta = []  # delta[i] = None (not expanded) or list of ids / -1
        self.get(bf.init)

    def get(self, S: int) -> int:
        i = self.id.get(S)
        if i is None:
            i = len(self.sets)
            self.id[S] = i
            self.sets.append(S)
            self.cmask.append(self.bf.C(S))
            self.delta.append(None)
        return i

    def succ(self, i: int) -> list:
        d = self.delta[i]
        if d is None:
            S = self.sets[i]
            d = []
            for a in range(self.bf.A):
                S2 = self.bf.post(S, a)
                d.append(self.get(S2) if S2 else -1)
            self.delta[i] = d
        return d


# ---------------------------------------------------------------------------
# the incremental SAT relaxation P_k(T)
# ---------------------------------------------------------------------------

class Relaxation:
    """CNF for P_k(T) with BFS symmetry breaking (Ulyantsev-Zakirzyanov-Shalyto 2015).
    States can be added incrementally (clauses only grow)."""

    def __init__(self, k: int, A: int, NC: int, solver: str = "cadical195", clique=None,
                 functional=False):
        from pysat.solvers import Solver
        self.k, self.A, self.NC = k, A, NC
        self.functional = functional  # True: each info state in ONE F'-state (UB only)
        self.buf = []
        self.clique = list(clique) if clique else None
        self.top = 0
        self.Y = [[[self._new() for _ in range(k)] for _ in range(A)] for _ in range(k)]
        self.Z = [[self._new() for _ in range(NC)] for _ in range(k)]
        self.R = {}  # info id -> list of k vars
        self.solver = Solver(name=solver)
        self.nclauses = 0
        add = self.add
        Y, Z = self.Y, self.Z
        for q in range(k):
            for a in range(A):
                add([Y[q][a][j] for j in range(k)])
                for i in range(k):
                    for j in range(i + 1, k):
                        add([-Y[q][a][i], -Y[q][a][j]])
            add([Z[q][o] for o in range(NC)])
            for o in range(NC):
                for o2 in range(o + 1, NC):
                    add([-Z[q][o], -Z[q][o2]])
        if self.clique is None:
            self._bfs()
            self.I = None
        else:
            # clique symmetry breaking: clique member i is visited by state i; the
            # initial state is free (exactly-one variables I_q).
            self.I = [self._new() for _ in range(k)]
            add(list(self.I))
            for i in range(k):
                for j in range(i + 1, k):
                    add([-self.I[i], -self.I[j]])

    def _new(self) -> int:
        self.top += 1
        return self.top

    def add(self, cl):
        self.buf.append(cl)
        self.nclauses += 1

    def flush(self):
        if self.buf:
            self.solver.append_formula(self.buf)
            self.buf = []

    def _bfs(self):
        k, A, Y, add = self.k, self.A, self.Y, self.add
        if k <= 1 or A == 0:
            return
        t = {(i, j): self._new() for i in range(k) for j in range(i + 1, k)}
        p = {(j, i): self._new() for j in range(1, k) for i in range(j)}
        m = {(i, a, j): self._new() for i in range(k) for j in range(i + 1, k) for a in range(A)}
        for i in range(k):
            for j in range(i + 1, k):
                add([-t[i, j]] + [Y[i][a][j] for a in range(A)])
                for a in range(A):
                    add([-Y[i][a][j], t[i, j]])
        for j in range(1, k):
            add([p[j, i] for i in range(j)])
            for i in range(j):
                add([-p[j, i], t[i, j]])
                for i2 in range(i):
                    add([-p[j, i], -t[i2, j]])
                add([p[j, i], -t[i, j]] + [t[i2, j] for i2 in range(i)])
        for j in range(1, k - 1):
            for i in range(j):
                for i2 in range(i):
                    add([-p[j, i], -p[j + 1, i2]])
        for i in range(k):
            for j in range(i + 1, k):
                for a in range(A):
                    add([-m[i, a, j], Y[i][a][j]])
                    for a2 in range(a):
                        add([-m[i, a, j], -Y[i][a2][j]])
                    add([m[i, a, j], -Y[i][a][j]] + [Y[i][a2][j] for a2 in range(a)])
        for j in range(1, k - 1):
            for i in range(j):
                for a in range(A):
                    for a2 in range(a):
                        add([-p[j, i], -p[j + 1, i], -m[i, a, j], -m[i, a2, j + 1]])

    def add_state(self, sid: int, cmask: int, initial: bool):
        k = self.k
        R = [self._new() for _ in range(k)]
        self.R[sid] = R
        self.add(list(R))  # every reachable info state is visited by some q (redundant)
        if self.functional:
            for q in range(k):
                for q2 in range(q + 1, k):
                    self.add([-R[q], -R[q2]])
        for o in range(self.NC):
            if not (cmask >> o) & 1:
                for q in range(k):
                    self.add([-R[q], -self.Z[q][o]])
        if initial:
            if self.I is None:
                self.add([R[0]])
            else:
                for q in range(k):
                    self.add([-self.I[q], R[q]])
        if self.clique is not None and sid in self.clique:
            self.add([R[self.clique.index(sid)]])

    def add_edge(self, s: int, a: int, t: int):
        Rs, Rt, Y, k = self.R[s], self.R[t], self.Y, self.k
        buf = self.buf
        for q in range(k):
            nr = -Rs[q]
            Yq = Y[q][a]
            for q2 in range(k):
                buf.append([nr, -Yq[q2], Rt[q2]])
        self.nclauses += k * k

    def add_incompatible(self, s: int, t: int):
        Rs, Rt = self.R[s], self.R[t]
        for q in range(self.k):
            self.add([-Rs[q], -Rt[q]])

    def solve(self, deadline=None, chunk=20000):
        self.flush()
        if deadline is None:
            return self.solver.solve()
        while True:
            if time.perf_counter() > deadline:
                return None
            self.solver.conf_budget(chunk)
            r = self.solver.solve_limited()
            if r is not None:
                return r

    def model_dfa(self):
        val = set(l for l in self.solver.get_model() if l > 0)
        k, A, NC = self.k, self.A, self.NC
        delta = [[next(j for j in range(k) if self.Y[q][a][j] in val) for a in range(A)] for q in range(k)]
        out = [next(o for o in range(NC) if self.Z[q][o] in val) for q in range(k)]
        if self.I is not None:
            q0 = next(q for q in range(k) if self.I[q] in val)
            perm = list(range(k))
            perm[0], perm[q0] = q0, 0  # new index -> old index (swap 0 and q0)
            inv = {old: new for new, old in enumerate(perm)}
            delta = [[inv[delta[perm[n]][a]] for a in range(A)] for n in range(k)]
            out = [out[perm[n]] for n in range(k)]
        return delta, out

    def close(self):
        self.solver.delete()


# ---------------------------------------------------------------------------
# verification of a candidate complete DFA against the whole of F
# ---------------------------------------------------------------------------

def verify_product(reg: InfoRegistry, delta, out, max_cex: int = 1, budget=None):
    """BFS over pairs (S, q) = (V_F(s), delta'(s)), s in L(F).  Returns a list of
    counterexample strings (each a list of observation indices; shortest first) --
    empty iff the DFA satisfies (*).  Visits <= |reachable info states| * k pairs."""
    start = (0, 0)
    parent = {start: None}
    queue = deque([start])
    cex = []
    bad_sets = set()
    A = reg.bf.A
    while queue:
        node = queue.popleft()
        i, q = node
        if not (reg.cmask[i] >> out[q]) & 1:
            if i not in bad_sets:
                bad_sets.add(i)
                path = []
                x = node
                while parent[x] is not None:
                    x, a = parent[x]
                    path.append(a)
                cex.append(path[::-1])
                if len(cex) >= max_cex:
                    return cex, len(parent)
            continue
        d = reg.succ(i)
        dq = delta[q]
        for a in range(A):
            j = d[a]
            if j < 0:
                continue
            nxt = (j, dq[a])
            if nxt not in parent:
                parent[nxt] = (node, a)
                queue.append(nxt)
        if budget is not None and len(parent) > budget:
            raise MemoryError("verification budget")
    return cex, len(parent)


def verify_antichain(bf: BitFilter, delta, out, max_cex: int = 1):
    """Antichain search over triples (v, q, S) with v in S = V_F(s), q = delta'(s):
    keeps, for each (v, q), only the subset-minimal S seen (proof.md, Lemma 4).
    Bad triple: out(q) not in C(S).  Returns counterexample strings."""
    n, A = bf.n, bf.A
    anti = {}  # (v,q) -> list of minimal S
    parent = {}
    queue = deque()
    cex = []

    def insert(v, q, S, par):
        key = (v, q)
        L = anti.get(key)
        if L is None:
            anti[key] = [S]
        else:
            for T in L:
                if T & S == T:  # T subset of S: dominated
                    return
            anti[key] = [T for T in L if T & S != S] + [S]
        node = (v, q, S)
        parent[node] = par
        queue.append(node)

    S0 = bf.init
    x = S0
    while x:
        low = x & -x
        insert(low.bit_length() - 1, 0, S0, None)
        x ^= low
    seen_bad = set()
    visited = 0
    while queue:
        node = queue.popleft()
        v, q, S = node
        if S not in anti.get((v, q), ()):
            continue  # removed by a smaller set later
        visited += 1
        if not (bf.C(S) >> out[q]) & 1:
            if S not in seen_bad:
                seen_bad.add(S)
                path = []
                x = node
                while parent[x] is not None:
                    x, a = parent[x]
                    path.append(a)
                cex.append(path[::-1])
                if len(cex) >= max_cex:
                    return cex, visited
            continue
        dq = delta[q]
        for a in range(A):
            sv = bf.succ[a][v]
            if not sv:
                continue
            S2 = bf.post(S, a)
            q2 = dq[a]
            x = sv
            while x:
                low = x & -x
                insert(low.bit_length() - 1, q2, S2, (node, a))
                x ^= low
    return cex, visited


class VerifyTimeout(Exception):
    pass


def verify_antichain_reg(reg: InfoRegistry, delta, out, max_cex: int = 1, deadline=None):
    """Same search as verify_antichain, but the set component is an info-state id of the
    registry (every S occurring is exactly V_F(s), Lemma 4(a)), so post-images and
    colour sets are memoised.  Returns (counterexample strings, #processed triples)."""
    bf = reg.bf
    A = bf.A
    sets, cm = reg.sets, reg.cmask
    anti = {}
    parent = {}
    queue = deque()
    cex = []

    def insert(v, q, sid, par):
        key = (v, q)
        L = anti.get(key)
        S = sets[sid]
        if L is None:
            anti[key] = [sid]
        else:
            for t in L:
                T = sets[t]
                if T & S == T:
                    return
            anti[key] = [t for t in L if sets[t] & S != S] + [sid]
        node = (v, q, sid)
        parent[node] = par
        queue.append(node)

    x = sets[0]
    while x:
        low = x & -x
        insert(low.bit_length() - 1, 0, 0, None)
        x ^= low
    seen_bad = set()
    visited = 0
    succv = bf.succ
    while queue:
        node = queue.popleft()
        v, q, sid = node
        if sid not in anti.get((v, q), ()):
            continue
        visited += 1
        if deadline is not None and not (visited & 1023) and time.perf_counter() > deadline:
            raise VerifyTimeout
        if not (cm[sid] >> out[q]) & 1:
            if sid not in seen_bad:
                seen_bad.add(sid)
                path = []
                y = node
                while parent[y] is not None:
                    y, a = parent[y]
                    path.append(a)
                cex.append(path[::-1])
                if len(cex) >= max_cex:
                    return cex, visited
            continue
        d = reg.succ(sid)
        dq = delta[q]
        for a in range(A):
            sv = succv[a][v]
            if not sv:
                continue
            t = d[a]
            q2 = dq[a]
            y = sv
            while y:
                low = y & -y
                insert(low.bit_length() - 1, q2, t, (node, a))
                y ^= low
    return cex, visited


# ---------------------------------------------------------------------------
# incompatibility inside the sample (sound lower bounds / redundant clauses)
# ---------------------------------------------------------------------------

def incompatible_pairs(reg: InfoRegistry, T: list, Tset: set):
    """Pairs of T-states that are incompatible already via T-internal transitions
    (least fixpoint from colour-disjoint pairs, backwards along equal symbols).
    Sound: every such pair is incompatible in the full determinisation."""
    A = reg.bf.A
    pos = {s: i for i, s in enumerate(T)}
    n = len(T)
    pred = [[[] for _ in range(n)] for _ in range(A)]
    for s in T:
        d = reg.delta[s]
        if d is None:
            continue
        for a in range(A):
            t = d[a]
            if t >= 0 and t in Tset:
                pred[a][pos[t]].append(pos[s])
    adj = [0] * n
    queue = deque()
    cm = [reg.cmask[s] for s in T]
    for i in range(n):
        ci = cm[i]
        for j in range(i + 1, n):
            if ci & cm[j] == 0:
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


def greedy_clique(adj, n):
    order = sorted(range(n), key=lambda v: -bin(adj[v]).count("1"))
    best = []
    for start in order[:30]:
        cl = [start]
        cand = adj[start]
        for v in order:
            if (cand >> v) & 1:
                cl.append(v)
                cand &= adj[v]
        if len(cl) > len(best):
            best = cl
    return best


# ---------------------------------------------------------------------------
# main loop
# ---------------------------------------------------------------------------

class Result(dict):
    __getattr__ = dict.get


def lazy_min(F, *, time_limit=None, seed=64, verifier="product", max_cex=4, incompat=True,
             clique_lb=True, solver="cadical195", log=None, bf=None, k_start=None,
             verify_budget=None):
    """Exact minimum number of states of a deterministic filter output-simulating F.
    Returns Result(min, lb, ub, witness=(delta, out, syms, colours), sample=|T|,
    discovered=#info states touched, iterations, seconds, optimal)."""
    t0 = time.perf_counter()
    deadline = None if time_limit is None else t0 + time_limit
    if bf is None:
        bf = BitFilter(F)
    if bf.init == 0 or bf.A == 0:
        o = (bf.C(bf.init) & -bf.C(bf.init)).bit_length() - 1 if bf.init else 0
        return Result(min=1, lb=1, ub=1, witness=([[0] * bf.A], [max(o, 0)]), sample=1,
                      discovered=1, iterations=0, seconds=time.perf_counter() - t0, optimal=True)
    reg = InfoRegistry(bf)
    T, Tset = [], set()
    waiting = {}  # target id not in T -> list of (src, a) with src in T
    encs = []  # live relaxations that must receive new states

    def add_to_T(s):
        if s in Tset:
            return
        Tset.add(s)
        T.append(s)
        d = reg.succ(s)
        for enc in encs:
            enc.add_state(s, reg.cmask[s], s == 0)
        for a, t in enumerate(d):
            if t < 0:
                continue
            if t in Tset:
                for enc in encs:
                    enc.add_edge(s, a, t)
            else:
                waiting.setdefault(t, []).append((s, a))
        for (src, a) in waiting.pop(s, ()):
            for enc in encs:
                enc.add_edge(src, a, s)

    # seed: BFS prefix of the determinisation (prefix-closed)
    q = deque([0])
    seen = {0}
    while q and len(T) < seed:
        s = q.popleft()
        add_to_T(s)
        for t in reg.succ(s):
            if t >= 0 and t not in seen:
                seen.add(t)
                q.append(t)

    lb = 1
    if clique_lb:
        adj = incompatible_pairs(reg, T, Tset)
        lb = max(1, len(greedy_clique(adj, len(T))))
    if k_start is not None:
        lb = max(lb, k_start)  # caller guarantees k_start is a valid lower bound
    k = lb
    iterations = 0
    vstats = []
    while True:
        enc = Relaxation(k, bf.A, bf.NC, solver)
        encs[:] = [enc]
        for s in T:
            enc.add_state(s, reg.cmask[s], s == 0)
        for s in T:
            for a, t in enumerate(reg.delta[s]):
                if t >= 0 and t in Tset:
                    enc.add_edge(s, a, t)
        if incompat and len(T) <= 4000:
            adj = incompatible_pairs(reg, T, Tset)
            for i in range(len(T)):
                x = adj[i] >> (i + 1)
                j = i + 1
                while x:
                    if x & 1:
                        enc.add_incompatible(T[i], T[j])
                    x >>= 1
                    j += 1
        while True:
            r = enc.solve(deadline)
            iterations += 1
            if r is None:
                enc.close()
                return Result(min=None, lb=k, ub=None, witness=None, sample=len(T),
                              discovered=len(reg.sets), iterations=iterations,
                              seconds=time.perf_counter() - t0, optimal=False)
            if r is False:
                if log:
                    log(f"k={k}: UNSAT on |T|={len(T)} (discovered {len(reg.sets)})")
                enc.close()
                k += 1
                break
            delta, out = enc.model_dfa()
            if verifier == "product":
                cex, vis = verify_product(reg, delta, out, max_cex, verify_budget)
            else:
                cex, vis = verify_antichain(bf, delta, out, max_cex)
            vstats.append(vis)
            if not cex:
                enc.close()
                if log:
                    log(f"k={k}: SAT and verified (|T|={len(T)}, visited {vis})")
                return Result(min=k, lb=k, ub=k, witness=(delta, out), sample=len(T),
                              discovered=len(reg.sets), iterations=iterations,
                              seconds=time.perf_counter() - t0, optimal=True,
                              verify_visits=max(vstats))
            before = len(T)
            for path in cex:
                s = 0
                add_to_T(0)
                for a in path:
                    s = reg.succ(s)[a]
                    add_to_T(s)
            assert len(T) > before, "refinement made no progress (bug)"
            if log:
                log(f"k={k}: refine |T| {before}->{len(T)}")


def to_filter(bf: BitFilter, delta, out, Y=None, C=None):
    """Convert a complete DFA (delta, out) to a repository Filter (for checking)."""
    from filters import Filter
    k = len(delta)
    tr = [(q, bf.syms[a], delta[q][a]) for q in range(k) for a in range(bf.A)]
    return Filter.from_transitions(tr, [0], {q: {bf.colours[out[q]]} for q in range(k)},
                                   states=range(k), observations=Y if Y is not None else bf.syms,
                                   colour_set=C if C is not None else bf.colours)


# ---------------------------------------------------------------------------
# v2: anytime two-sided search with clique symmetry breaking and antichain checks
# ---------------------------------------------------------------------------

def _clique_in_T(reg, T, Tset, node_limit=20000):
    """A clique of pairwise incompatible T-states (incompatibility witnessed inside T),
    preferring one that contains the initial info state (id 0)."""
    from minimize import max_clique  # repository B&B max-clique on bitset graphs
    adj = incompatible_pairs(reg, T, Tset)
    cl, _ = max_clique(adj, node_limit)
    pos0 = T.index(0)
    cl0, _ = max_clique(adj, node_limit, must_contain=pos0)
    if len(cl0) >= len(cl):
        cl = cl0
    if pos0 in cl:
        cl = [pos0] + [x for x in cl if x != pos0]
    return [T[i] for i in cl], adj


class Lazy:
    """State shared by all queries: registry, sample T, bounds."""

    def __init__(self, F=None, bf=None, seed=64, verifier="hybrid", max_cex=8,
                 symmetry="clique", incompat=True, solver="cadical195", log=None):
        self.bf = bf if bf is not None else BitFilter(F)
        self.reg = InfoRegistry(self.bf)
        self.T, self.Tset, self.waiting, self.encs = [], set(), {}, []
        self.verifier, self.max_cex, self.symmetry = verifier, max_cex, symmetry
        self.incompat, self.solver, self.log = incompat, solver, log
        self.sat_calls = self.refinements = self.verify_visits = 0
        self.probe_budget = 20000
        from collections import OrderedDict
        self.cache = OrderedDict()  # (k, functional) -> live Relaxation (UNKNOWN so far)
        self.max_cached = 3
        self.gclique = []  # pairwise incompatible info states (in the full det), all in T
        q = deque([0])
        seen = {0}
        while q and len(self.T) < seed:
            s = q.popleft()
            self.add_to_T(s)
            for t in self.reg.succ(s):
                if t >= 0 and t not in seen:
                    seen.add(t)
                    q.append(t)

    def tclique(self):
        """(clique, adjacency) for the current sample, cached while T is unchanged."""
        c = getattr(self, "_clc", None)
        if c is None or c[0] != len(self.T):
            cl, adj = _clique_in_T(self.reg, self.T, self.Tset)
            self._clc = c = (len(self.T), cl, adj)
        return list(c[1]), c[2]

    def add_to_T(self, s):
        if s in self.Tset:
            return False
        reg = self.reg
        self.Tset.add(s)
        self.T.append(s)
        d = reg.succ(s)
        for enc in self.encs:
            enc.add_state(s, reg.cmask[s], s == 0)
        for a, t in enumerate(d):
            if t < 0:
                continue
            if t in self.Tset:
                for enc in self.encs:
                    enc.add_edge(s, a, t)
            else:
                self.waiting.setdefault(t, []).append((s, a))
        for (src, a) in self.waiting.pop(s, ()):
            for enc in self.encs:
                enc.add_edge(src, a, s)
        return True

    def check(self, delta, out, deadline=None):
        if self.verifier == "product":
            cex, vis = verify_product(self.reg, delta, out, self.max_cex)
        elif self.verifier == "antichain":
            cex, vis = verify_antichain(self.bf, delta, out, self.max_cex)
        else:  # "hybrid": cheap bounded product search first, complete antichain second
            try:
                cex, vis = verify_product(self.reg, delta, out, self.max_cex,
                                          budget=self.probe_budget)
            except MemoryError:  # budget exhausted without a verdict
                cex, vis = verify_antichain_reg(self.reg, delta, out, self.max_cex, deadline)
        self.verify_visits = max(self.verify_visits, vis)
        return cex

    def refine(self, cex):
        before = len(self.T)
        for path in cex:
            s = 0
            for a in path:
                s = self.reg.succ(s)[a]
                self.add_to_T(s)
        if len(self.T) == before:
            raise AssertionError("refinement made no progress (soundness bug)")
        self.refinements += 1

    def query(self, k, deadline=None, conflicts=None, functional=False):
        """CEGAR for 'is there a k-state simulator?'.  Returns ('UNSAT', None),
        ('SAT', (delta, out)) with a VERIFIED witness, or ('UNKNOWN', None)."""
        clique = None
        if self.symmetry == "clique":
            cl, adj = self.tclique()
            if len(self.gclique) > len(cl):
                cl = list(self.gclique)
            if len(cl) > k:
                return "UNSAT", None
            clique = cl
        else:
            adj = incompatible_pairs(self.reg, self.T, self.Tset) if self.incompat else None
        key = (k, functional)
        if key in self.cache:
            enc = self.cache.pop(key)
            self.cache[key] = enc  # most recently used
            return self._run(enc, key, deadline, conflicts, functional)
        enc = Relaxation(k, self.bf.A, self.bf.NC, self.solver, clique=clique,
                         functional=functional)
        self.cache[key] = enc
        while len(self.cache) > self.max_cached:
            old = next(iter(self.cache))
            self.cache.pop(old).close()
        self.encs[:] = list(self.cache.values())
        reg, T, Tset = self.reg, self.T, self.Tset
        for s in T:
            enc.add_state(s, reg.cmask[s], s == 0)
        for s in T:
            for a, t in enumerate(reg.delta[s]):
                if t >= 0 and t in Tset:
                    enc.add_edge(s, a, t)
        if clique is not None:
            for i in range(len(clique)):
                for j in range(i + 1, len(clique)):
                    enc.add_incompatible(clique[i], clique[j])
        if self.incompat and adj is not None:
            for i in range(len(T)):
                x = adj[i] >> (i + 1)
                j = i + 1
                while x:
                    if x & 1:
                        enc.add_incompatible(T[i], T[j])
                    x >>= 1
                    j += 1
        return self._run(enc, key, deadline, conflicts, functional)

    def _run(self, enc, key, deadline, conflicts, functional):
        spent = 0
        done = True
        try:
            while True:
                if deadline is not None and time.perf_counter() > deadline:
                    done = False
                    return "UNKNOWN", None
                chunk = 20000 if conflicts is None else max(1, min(20000, conflicts - spent))
                enc.flush()
                enc.solver.conf_budget(chunk)
                r = enc.solver.solve_limited()
                self.sat_calls += 1
                if r is None:
                    spent += chunk
                    if conflicts is not None and spent >= conflicts:
                        done = False  # keep the solver (and its learnt clauses) for later
                        return "UNKNOWN", None
                    continue
                if r is False:
                    return ("NOQUOT" if functional else "UNSAT"), None
                delta, out = enc.model_dfa()
                try:
                    cex = self.check(delta, out, deadline)
                except VerifyTimeout:
                    done = False
                    return "UNKNOWN", None
                if not cex:
                    return "SAT", _trim_dfa(delta, out)
                self.refine(cex)
        finally:
            if done:
                self.cache.pop(key, None)
                enc.close()
            self.encs[:] = list(self.cache.values())


def _trim_dfa(delta, out):
    """Restrict a complete DFA (initial 0) to its reachable states, renumbered."""
    order, idx = [0], {0: 0}
    i = 0
    while i < len(order):
        q = order[i]
        i += 1
        for t in delta[q]:
            if t not in idx:
                idx[t] = len(order)
                order.append(t)
    return [[idx[t] for t in delta[q]] for q in order], [out[q] for q in order]


def explore(reg, budget):
    """Expand the registry breadth-first; True iff the whole determinisation was
    materialised within ``budget`` info states."""
    i = 0
    while i < len(reg.sets):
        if len(reg.sets) > budget:
            return False
        reg.succ(i)
        i += 1
    return True


def unconstrained(reg, full):
    """Greatest set of (fully explored) info states all of whose descendants carry every
    colour (proof.md, Lemma 3): they impose no constraint on a complete simulator."""
    n = len(reg.sets)
    free = [reg.cmask[i] == full for i in range(n)]
    pred = [[] for _ in range(n)]
    for i in range(n):
        for t in reg.delta[i]:
            if t >= 0:
                pred[t].append(i)
    stack = [i for i in range(n) if not free[i]]
    while stack:
        t = stack.pop()
        for i in pred[t]:
            if free[i]:
                free[i] = False
                stack.append(i)
    return free


def moore_ub(reg, A, NC):
    """Valid simulator from the full determinisation: one colour per info state (the
    globally most frequent admissible one), Moore minimisation with 'undefined' as a
    distinguished value, then completion by self-loops."""
    n = len(reg.sets)
    freq = [sum(1 for i in range(n) if (reg.cmask[i] >> o) & 1) for o in range(NC)]
    choice = []
    for i in range(n):
        opts = [o for o in range(NC) if (reg.cmask[i] >> o) & 1]
        choice.append(max(opts, key=lambda o: (freq[o], -o)))
    block = choice[:]
    nb = len(set(block))
    while True:
        sig = {}
        new = []
        for i in range(n):
            key = (block[i],) + tuple(block[t] if t >= 0 else -1 for t in reg.delta[i])
            new.append(sig.setdefault(key, len(sig)))
        if len(sig) == nb:
            break
        block, nb = new, len(sig)
    # renumber so that the initial info state (id 0) is block 0
    ren = {block[0]: 0}
    for b in block:
        if b not in ren:
            ren[b] = len(ren)
    k = len(ren)
    delta = [[None] * A for _ in range(k)]
    out = [0] * k
    for i in range(n):
        b = ren[block[i]]
        out[b] = choice[i]
        for a, t in enumerate(reg.delta[i]):
            if t >= 0:
                delta[b][a] = ren[block[t]]
    delta = [[delta[q][a] if delta[q][a] is not None else q for a in range(A)] for q in range(k)]
    return _trim_dfa(delta, out)


def greedy_quotient(reg, A, free, work_limit=3_000_000):
    """RPNI-style merge-and-fold over the constrained info states of a FULLY explored
    determinisation: states are merged first-fit in BFS order when the closure of the
    merge (successors of merged blocks merged recursively) leaves every block with a
    common admissible colour.  The quotient, completed by self-loops (unconstrained
    successors are dropped, Lemma 3), is a valid simulator.  Returns (delta, out) or
    None if the work limit is hit."""
    n = len(reg.sets)
    cons = [i for i in range(n) if not free[i]]
    par = list(range(n))
    mask = list(reg.cmask)
    succ = [[(t if t >= 0 and not free[t] else -1) for t in reg.delta[i]] for i in range(n)]
    work = 0

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    def try_merge(x, y):
        nonlocal work
        log = []
        stack = [(x, y)]
        while stack:
            a, b = stack.pop()
            ra, rb = find(a), find(b)
            work += 1
            if ra == rb:
                continue
            m = mask[ra] & mask[rb]
            if m == 0:
                for (kind, idx, old) in reversed(log):
                    if kind == 0:
                        par[idx] = old
                    elif kind == 1:
                        mask[idx] = old
                    else:
                        succ[idx[0]][idx[1]] = old
                return False
            if ra > rb:
                ra, rb = rb, ra
            log.append((0, rb, par[rb]))
            par[rb] = ra
            log.append((1, ra, mask[ra]))
            mask[ra] = m
            for c in range(A):
                sa, sb = succ[ra][c], succ[rb][c]
                if sb >= 0:
                    if sa >= 0:
                        stack.append((sa, sb))
                    else:
                        log.append((2, (ra, c), sa))
                        succ[ra][c] = sb
        return True

    reps = []
    for i in cons:
        if work > work_limit:
            break  # stop merging: the current partition is still closed (every
                   # successful merge was closed recursively), so it is a valid quotient
        if find(i) != i:
            continue
        merged = False
        for r in reps:
            if find(r) != r:
                continue
            if try_merge(r, i):
                merged = True
                break
        if not merged:
            reps.append(i)
    roots = {}
    for i in cons:
        r = find(i)
        if r not in roots:
            roots[r] = len(roots)
    r0 = find(0)
    order = [r0] + [r for r in roots if r != r0]
    ren = {r: j for j, r in enumerate(order)}
    delta, out = [], []
    for r in order:
        row = []
        for c in range(A):
            t = succ[r][c]
            row.append(ren[find(t)] if t >= 0 else ren[r])
        delta.append(row)
        out.append((mask[r] & -mask[r]).bit_length() - 1)
    return _trim_dfa(delta, out)


def solve(F=None, *, time_limit=None, bf=None, seed=64, verifier="hybrid", max_cex=8,
          symmetry="clique", incompat=True, solver="cadical195", log=None,
          budget0=2000, quotient_ub=True, det_budget=5000, full_clique_limit=3000, kcap=150,
          chromatic=True, cover=True, cover_limit=3000):
    """Anytime exact minimiser (proof.md, Theorem 2).
    Phase A (upper bound): CEGAR with the *functional* (quotient) restriction, k
    ascending from the clique bound, conflict budget B.  Any verified model is a valid
    simulator.  Phase B (rounds, conflict budget B doubled per round): descend from ub-1 with the exact
    relational relaxation while answers are SAT, then ascend from lb while answers are
    UNSAT.  Stops when lb == ub (optimal) or at the deadline (proven lb <= min <= ub)."""
    t0 = time.perf_counter()
    deadline = None if time_limit is None else t0 + time_limit
    L = Lazy(F, bf=bf, seed=seed, verifier=verifier, max_cex=max_cex, symmetry=symmetry,
             incompat=incompat, solver=solver, log=log)
    bfx = L.bf
    if bfx.init == 0 or bfx.A == 0:
        c0 = bfx.C(bfx.init) if bfx.init else 1
        o = (c0 & -c0).bit_length() - 1
        return Result(min=1, lb=1, ub=1, witness=([[0] * bfx.A], [o]), sample=1, discovered=1,
                      seconds=time.perf_counter() - t0, optimal=True)
    lb, ub, best = 1, None, None
    trace = []

    def note(kind, k, st):
        trace.append((round(time.perf_counter() - t0, 3), kind, k, st, len(L.T)))
        if log:
            log(f"{kind} k={k}: {st}  |T|={len(L.T)} disc={len(L.reg.sets)}")

    def timeout():
        return deadline is not None and time.perf_counter() > deadline

    def clique_lb():
        if symmetry == "clique":
            return max(len(L.gclique), len(L.tclique()[0]))
        return 1

    lb = max(1, clique_lb())
    B = budget0
    full_det = explore(L.reg, det_budget) if det_budget else False
    if full_det:
        W = moore_ub(L.reg, bfx.A, bfx.NC)
        cex = L.check(*W)
        assert not cex, "Moore upper bound failed verification (bug)"
        ub, best = len(W[0]), W
        note("moore", ub, "SAT")
        # whole-determinisation clique: add its members (with access paths) to T
        allT = list(range(len(L.reg.sets)))
        free = unconstrained(L.reg, (1 << bfx.NC) - 1)
        if not free[0]:
            W = greedy_quotient(L.reg, bfx.A, free)
            if W is not None:
                cex = L.check(*W)
                assert not cex, "greedy quotient failed verification (bug)"
                if len(W[0]) < ub:
                    ub, best = len(W[0]), W
                note("greedy", len(W[0]), "SAT")
        if not free[0] and cover and len(L.reg.sets) <= cover_limit:
            # relational (cover) greedy, proof.md Proposition 10; re-verified below
            from cover_greedy import cover_greedy
            allc = list(range(len(L.reg.sets)))
            adj_all = incompatible_pairs(L.reg, allc, set(allc))
            cdl = time.perf_counter() + (0.1 * (deadline - time.perf_counter())
                                         if deadline is not None else 20.0)
            W = cover_greedy(L.reg, bfx.A, deadline=cdl, restarts=8, free=free, adj=adj_all,
                             cap=ub)
            if W is not None:
                cex = L.check(*W)
                assert not cex, "cover greedy failed verification (bug)"
                note("cover", len(W[0]), "SAT")
                if len(W[0]) < ub:
                    ub, best = len(W[0]), W
        if free[0]:
            W = ([[0] * bfx.A], [0])
            return Result(min=1, lb=1, ub=1, witness=W, sample=len(L.T),
                          discovered=len(L.reg.sets), seconds=time.perf_counter() - t0,
                          optimal=True, trace=trace)
        cons = [i for i in allT if not free[i]]
        if symmetry == "clique" and len(cons) <= full_clique_limit:
            cl, _ = _clique_in_T(L.reg, cons, set(cons))
            par = {0: None}
            dq = deque([0])
            while dq:
                x = dq.popleft()
                for a, t in enumerate(L.reg.delta[x]):
                    if t >= 0 and t not in par and not free[t]:
                        par[t] = x
                        dq.append(t)
            for c in cl:
                path = []
                x = c
                while x is not None:
                    path.append(x)
                    x = par[x]
                for x in reversed(path):
                    L.add_to_T(x)
            lb = max(lb, len(cl))
            L.gclique = cl
            if chromatic:
                from chromatic import chromatic_lb
                adjc = incompatible_pairs(L.reg, cons, set(cons))
                pos = {x: i for i, x in enumerate(cons)}
                cdl = time.perf_counter() + (0.15 * (deadline - time.perf_counter())
                                             if deadline is not None else 30.0)
                chi, _ = chromatic_lb(adjc, len(cons), [pos[x] for x in cl], cdl,
                                      budget=50000, cmax=ub - 1 if ub else None)
                if chi > lb:
                    note("chromatic", chi, "LB")
                    lb = chi
        quotient_ub = False
    while (ub is None or lb < ub) and not timeout():
        # (1) ascend from the proven lower bound while the answers are UNSAT
        while (ub is None or lb < ub) and lb <= kcap and not timeout():
            st, W = L.query(lb, deadline, B)
            note("asc", lb, st)
            if st == "UNSAT":
                lb += 1
            else:
                if st == "SAT":
                    ub, best = len(W[0]), W
                break
        # (2) descend from the best simulator while the answers are SAT
        while ub is not None and lb < ub and ub - 1 <= kcap and not timeout():
            st, W = L.query(ub - 1, deadline, B)
            note("desc", ub - 1, st)
            if st == "SAT":
                ub, best = len(W[0]), W
            else:
                if st == "UNSAT":
                    lb = max(lb, ub)
                break
        # (3) no simulator yet: exponential probes above lb (relational and, optionally,
        #     the quotient restriction), each with the current budget
        if ub is None and not timeout():
            step = 1
            while lb + step <= kcap and not timeout():
                k = lb + step
                st, W = L.query(k, deadline, B)
                note("probe", k, st)
                if st != "SAT" and quotient_ub and not timeout():
                    st, W = L.query(k, deadline, B, functional=True)
                    note("probe-quot", k, st)
                if st == "SAT":
                    ub, best = len(W[0]), W
                    break
                step *= 2
        lb = max(lb, clique_lb())
        if lb > kcap and (ub is None or lb < ub):
            break  # beyond the encodable range: report the proven bounds
        B *= 2
    for enc in list(L.cache.values()):
        enc.close()
    L.cache.clear()
    opt = ub is not None and lb >= ub
    return Result(min=ub if opt else None, lb=lb, ub=ub, witness=best,
                  sample=len(L.T), discovered=len(L.reg.sets), iterations=L.sat_calls,
                  refinements=L.refinements, verify_visits=L.verify_visits,
                  seconds=time.perf_counter() - t0, optimal=opt, trace=trace, lazy=L)
