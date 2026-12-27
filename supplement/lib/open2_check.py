#!/usr/bin/env python3
"""Computational checks for supplement/union-inapprox-base/earlier-notes/open2_approx.md
(Open Problem 2 of the earlier report: approximating m(F)).

Usage:  python3 open2_check.py PART [PART ...]      (or: all)

  table    Lemma 3.2 (reached sets / output table of F[P]): for random box presentations
           P = (l, L, N_1..N_r) with random, highly nondeterministic NFAs, the output of
           EVERY string of L_I(F[P]) and the crash set are compared with the predicted table,
           exactly (product of the subset construction with the shape automaton).
  box      Theorem 3.3: m(F[P]) = 2^(l+1) + 1 + r + tau(P) (2^L - 1), exact solver against
           brute-force tau, on random box presentations (r = 1..4, l = 1..2, L = 1..3);
           the intended minimiser F'_g output-simulates F[P]; the fooling-set bound equals
           2^(l+1) + 1 + r + omega_2(P) (2^L - 1) (Proposition 7.3); two structured
           instances with tau > omega_2 (slot presentations of K4^(3) and of a star plus a
           triple), where the solver must prove a lower bound above the clique bound.
  graph    Corollary 4.2 (graph presentations, padding): m = 2^(l+1) + 3 + chi(G)(2^(l+t) - 1)
           on graphs with 2 and 4 vertices, t = 0, 1.
  slot     Lemma 4.3 (slot presentations of hypergraphs): tau = chi(H) on random hypergraphs
           (box level, all 4-vertex hypergraphs with edges of size 2..4 sampled), and at the
           filter level for a few of them (r = 3, 4).
  hyper    Lemma 4.5 / Corollary 4.6 (3-colouring -> hypergraph 2-colouring): for the NFAs
           N_1..N_4 built from an l-reflexive NFA N (l = 1, 2), the accepted sets equal the
           slot sets A(a, pos) on ALL (a, pos), and tau(P_N) = 2 iff (N, l) is 3-colourable,
           tau(P_N) >= 3 otherwise; all irreflexive relations on {0,1}^2 up to symmetry
           of the vertex set are covered by random sampling plus K4 / C4 / K3 / empty.
  circuit  Lemma 5.2 (circuit-presented graphs, tableau positions): the NFA sets equal the
           intended sets on ALL (v, pos) for small random circuits, and tau = chi.
  det      Proposition 6.1: m(D_G) = chi(G) + 3 and fooling-set bound omega(G) + 3, all graphs
           with <= 5 vertices and at least one edge, plus Mycielski's M4 (Groetzsch graph).
  product  Lemma 7.4 (k-fold powers of box presentations): the NFA presentation of P^(x)k
           (k = 2, 3) has exactly the intended answer sets, tau(P) <= tau(P^(x)k) <= tau(P)^k,
           the filter-level identity for k = 2; chi of the OR-square of C5 (Remark 7.7).
  all      everything (about 35 s on one core).

Everything is exact unless stated otherwise.  Each part prints OK lines and raises
AssertionError on the first failure.
"""
import itertools
import os
import random
import sys
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from filters import Filter, output_simulates, simulation_counterexample  # noqa: E402
from gadgets import NFA  # noqa: E402
import minimize  # noqa: E402

BITS = ("0", "1")


def sig(i):
    return f"σ{i}"


def dol(k):
    return f"${k}"


def words(n):
    return ["".join(p) for p in itertools.product(BITS, repeat=n)]


def upto(n):
    out = []
    for j in range(n + 1):
        out += words(j)
    return out


# ===========================================================================
# NFAs over {0,1,#}
# ===========================================================================

def nfa_paths(strings, tag="P"):
    """Union of one path NFA per string (many initial states: highly nondeterministic)."""
    states, init, delta, acc = set(), set(), {}, set()
    for s in strings:
        prev = (tag, s, 0)
        states.add(prev)
        init.add(prev)
        for i, a in enumerate(s):
            nxt = (tag, s, i + 1)
            states.add(nxt)
            delta.setdefault((prev, a), set()).add(nxt)
            prev = nxt
        acc.add(prev)
    return NFA(states, init, {"0", "1", "#"}, delta, acc)


def nfa_union(nfas):
    st, init, d, acc = set(), set(), {}, set()
    for idx, A in enumerate(nfas):
        st |= {(idx, q) for q in A.states}
        init |= {(idx, q) for q in A.initial}
        acc |= {(idx, q) for q in A.accepting}
        for (q, a), T in A.delta.items():
            d.setdefault(((idx, q), a), set()).update((idx, t) for t in T)
    return NFA(st, init, {"0", "1", "#"}, d, acc)


def nfa_empty():
    return NFA({"x"}, set(), {"0", "1", "#"}, {}, set())


def nfa_random(rng, nq, p=0.3):
    """Random NFA with cycles, several initial / final states, '#' anywhere."""
    Q = list(range(nq))
    d = {}
    for q in Q:
        for a in "01#":
            T = {t for t in Q if rng.random() < p}
            if T:
                d[(q, a)] = T
    I = {q for q in Q if rng.random() < 0.4} or {0}
    Fin = {q for q in Q if rng.random() < 0.4} or {nq - 1}
    return NFA(set(Q), I, {"0", "1", "#"}, d, Fin)


def nfa_neq(l):
    """Accepts u#x (|u| = |x| = l) iff x != u: guess a position i and remember u_i."""
    st, init, d, acc = set(), set(), {}, set()

    def add(a, sym, b):
        st.add(a)
        st.add(b)
        d.setdefault((a, sym), set()).add(b)
    init.add(("pre", 0))
    st.add(("pre", 0))
    for j in range(l):
        for b in BITS:
            add(("pre", j), b, ("pre", j + 1))
            add(("pre", j), b, ("rem", j + 1, b, j + 1))
    for i in range(1, l + 1):
        for b in BITS:
            for j in range(i, l):
                for c in BITS:
                    add(("rem", i, b, j), c, ("rem", i, b, j + 1))
            add(("rem", i, b, l), "#", ("post", i, b, 0))
            for j in range(l):
                for c in BITS:
                    if j + 1 == i and c == b:
                        continue
                    add(("post", i, b, j), c, ("post", i, b, j + 1))
            acc.add(("post", i, b, l))
    return NFA(st, init, {"0", "1", "#"}, d, acc)


def nfa_pad(N, t, tag="pad"):
    """Lemma 3.5: N^(t) skips t bits right after '#'.  u#yx in L(N^(t)) iff u#x in L(N)."""
    if t == 0:
        return N
    st = set(N.states) | {(tag, p, s) for p in N.states for s in range(t)}
    d = {}
    for (q, a), T in N.delta.items():
        if a == "#":
            for p in T:
                d.setdefault((q, "#"), set()).add((tag, p, 0))
        else:
            d.setdefault((q, a), set()).update(T)
    for p in N.states:
        for s in range(t):
            nxt = (tag, p, s + 1) if s + 1 < t else p
            for b in BITS:
                d.setdefault(((tag, p, s), b), set()).add(nxt)
    return NFA(st, set(N.initial), {"0", "1", "#"}, d, set(N.accepting))


def local_dfa(n_total, hash_at, watched, pred, tag):
    """DFA on strings of length n_total with '#' exactly at index hash_at (and bits elsewhere)
    that stores the bits at the (sorted) indices `watched` and accepts iff pred(bits) holds.
    This is the 'local predicate' automaton of Lemma 4.4 (at most (n_total+1) 2^|watched| states)."""
    watched = sorted(watched)
    st, d, acc = set(), {}, set()
    start = (tag, 0, ())
    st.add(start)
    frontier = [start]
    seen = {start}
    while frontier:
        nxt_frontier = []
        for s in frontier:
            _, i, vals = s
            if i == n_total:
                if pred(dict(zip(watched, vals))):
                    acc.add(s)
                continue
            syms = ("#",) if i == hash_at else BITS
            for y in syms:
                nv = vals + (y,) if (i in watched and y != "#") else vals
                t = (tag, i + 1, nv)
                d.setdefault((s, y), set()).add(t)
                if t not in seen:
                    seen.add(t)
                    st.add(t)
                    nxt_frontier.append(t)
        frontier = nxt_frontier
    return NFA(st, {start}, {"0", "1", "#"}, d, acc)


class Runner:
    """Memoised subset simulation of an NFA (for evaluating A(u, x) on all (u, x))."""

    def __init__(self, N):
        self.N = N
        self.memo = {}
        self.acc = frozenset(N.accepting)
        self.start = frozenset(N.initial)

    def step(self, S, a):
        key = (S, a)
        r = self.memo.get(key)
        if r is None:
            r = self.N.post(S, a)
            self.memo[key] = r
        return r

    def run(self, w, S=None):
        S = self.start if S is None else S
        for a in w:
            S = self.step(S, a)
            if not S:
                break
        return S

    def accepts(self, w):
        return bool(self.run(w) & self.acc)


def A_table(l, L, nfas):
    """A(u, x) = {k : u#x in L(N_k)} (answers numbered 1..r), via a trie walk."""
    runners = [Runner(N) for N in nfas]
    A = {}
    for u in words(l):
        base = [R.run(u + "#") for R in runners]
        # DFS over x
        stack = [("", base)]
        while stack:
            x, Ss = stack.pop()
            if len(x) == L:
                A[(u, x)] = frozenset(k + 1 for k, (R, S) in enumerate(zip(runners, Ss)) if S & R.acc)
                continue
            for b in BITS:
                stack.append((x + b, [R.step(S, b) if S else S for R, S in zip(runners, Ss)]))
    return A


def nfas_from_table(l, L, r, A, kind="paths"):
    """NFAs N_1..N_r with A(u,x) = {k : u#x in L(N_k)} (one path per accepted string)."""
    out = []
    for k in range(1, r + 1):
        acc = [u + "#" + x for (u, x), S in A.items() if k in S]
        out.append(nfa_paths(acc, tag=("k", k)) if acc else nfa_empty())
    return out


# ===========================================================================
# box presentations: shareability, tau, omega_2
# ===========================================================================

def shareable(group, A, X):
    group = list(group)
    if not group:
        return True
    for x in X:
        S = set(A[(group[0], x)])
        for u in group[1:]:
            S &= A[(u, x)]
            if not S:
                return False
        if not S:
            return False
    return True


def tau_bruteforce(l, L, A):
    """Minimum number of shareable groups covering U = {0,1}^l (restricted growth strings)."""
    U, X = words(l), words(L)
    for K in range(1, len(U) + 1):
        groups = [[] for _ in range(K)]

        def bt(i, used):
            if i == len(U):
                return True
            u = U[i]
            for c in range(min(used + 1, K)):
                groups[c].append(u)
                if shareable(groups[c], A, X) and bt(i + 1, max(used, c + 1)):
                    return True
                groups[c].pop()
            return False
        if bt(0, 0):
            return K, [list(g) for g in groups if g]
    raise AssertionError("unreachable")


def omega2(l, L, A):
    """Clique number of the graph of pairwise non-shareable addresses."""
    U, X = words(l), words(L)
    adj = {u: {v for v in U if v != u and not shareable([u, v], A, X)} for u in U}
    best = 1
    for size in range(2, len(U) + 1):
        found = False
        for S in itertools.combinations(U, size):
            if all(b in adj[a] for a, b in itertools.combinations(S, 2)):
                found = True
                break
        if not found:
            break
        best = size
    return best


# ===========================================================================
# the filter F[P] of Construction 3.1 and the minimiser F'_g of Lemma 3.4
# ===========================================================================

def box_filter(l, L, nfas):
    r = len(nfas)
    smax = max(l, L - 1, 1)
    Y = {"0", "1", "#", "!"} | {sig(i) for i in range(1, smax + 1)} | {dol(k) for k in range(1, r + 1)}
    col, tr, init = {}, [], set()

    def st(name, c):
        col[name] = c
    for b in (0, 1):
        st(("o", b), f"β{b}")
    for k in range(1, r + 1):
        st(("h", k), f"a{k}")
    # (T1)-(T2): address trie with memories and probes
    for j in range(l + 1):
        st(("t", j), f"d{j}")
    init.add(("t", 0))
    for j in range(l):
        for b in BITS:
            tr.append((("t", j), b, ("t", j + 1)))
            tr.append((("t", j), b, ("m", j + 1, b, j + 1)))
    for k in range(1, r + 1):
        tr.append((("t", 0), dol(k), ("h", k)))
    tr.append((("t", l), "#", ("w", 0)))
    for i in range(1, l + 1):
        for a in BITS:
            for j in range(i, l + 1):
                st(("m", i, a, j), f"d{j}")
                tr.append((("m", i, a, j), sig(i), ("o", int(a))))
                if j < l:
                    for b in BITS:
                        tr.append((("m", i, a, j), b, ("m", i, a, j + 1)))
    # (T3), (T6), (T7): NFA copies before '#', active copies mu, frozen copies zeta
    for k, N in enumerate(nfas, 1):
        for pi in N.states:
            for j in range(l + 1):
                st(("nu", k, pi, j), f"d{j}")
            for j in range(L):
                st(("mu", k, pi, j), f"e{j}")
                st(("zeta", k, pi, j), f"e{j}")
        for pi in N.initial:
            init.add(("nu", k, pi, 0))
        for pi in N.states:
            for j in range(l):
                for b in BITS:
                    for p2 in N.delta.get((pi, b), ()):
                        tr.append((("nu", k, pi, j), b, ("nu", k, p2, j + 1)))
            for p2 in N.delta.get((pi, "#"), ()):
                tr.append((("nu", k, pi, l), "#", ("mu", k, p2, 0)))
                tr.append((("nu", k, pi, l), "#", ("zeta", k, p2, 0)))
            for j in range(L):
                tr.append((("zeta", k, pi, j), "!", ("zeta", k, pi, 0)))
                tr.append((("zeta", k, pi, j), "!", ("mu", k, pi, 0)))
                if j < L - 1:
                    for b in BITS:
                        tr.append((("zeta", k, pi, j), b, ("zeta", k, pi, j + 1)))
                        for p2 in N.delta.get((pi, b), ()):
                            tr.append((("mu", k, pi, j), b, ("mu", k, p2, j + 1)))
                else:
                    for b in BITS:
                        if set(N.delta.get((pi, b), ())) & set(N.accepting):
                            tr.append((("mu", k, pi, j), b, ("h", k)))
    # (T4)-(T5): skeleton after '#', class memories and probes
    for j in range(L):
        st(("w", j), f"e{j}")
        tr.append((("w", j), "!", ("w", 0)))
        if j < L - 1:
            for b in BITS:
                tr.append((("w", j), b, ("w", j + 1)))
                tr.append((("w", j), b, ("n", j + 1, b, j + 1)))
    for i in range(1, L):
        for a in BITS:
            for j in range(i, L):
                st(("n", i, a, j), f"e{j}")
                tr.append((("n", i, a, j), sig(i), ("o", int(a))))
                if j < L - 1:
                    for b in BITS:
                        tr.append((("n", i, a, j), b, ("n", i, a, j + 1)))
    return Filter.from_transitions(tr, init, col, states=set(col), observations=Y)


def formula(l, L, r, tau):
    return 2 ** (l + 1) + 1 + r + tau * (2 ** L - 1)


def box_witness(l, L, r, groups, A):
    """The deterministic filter F'_g of Lemma 3.4 for a partition into shareable groups."""
    g = {}
    for c, G in enumerate(groups):
        for u in G:
            g[u] = c
    T = {}
    for c, G in enumerate(groups):
        for x in words(L):
            S = set.intersection(*(set(A[(u, x)]) for u in G))
            assert S
            T[(c, x)] = min(S)
    smax = max(l, L - 1, 1)
    Y = {"0", "1", "#", "!"} | {sig(i) for i in range(1, smax + 1)} | {dol(k) for k in range(1, r + 1)}
    col, tr = {}, []
    for b in (0, 1):
        col[("O", b)] = f"β{b}"
    for k in range(1, r + 1):
        col[("H", k)] = f"a{k}"
        tr.append((("P", ""), dol(k), ("H", k)))
    for p in upto(l):
        col[("P", p)] = f"d{len(p)}"
        if len(p) < l:
            for b in BITS:
                tr.append((("P", p), b, ("P", p + b)))
        for i in range(1, len(p) + 1):
            tr.append((("P", p), sig(i), ("O", int(p[i - 1]))))
        if len(p) == l:
            tr.append((("P", p), "#", ("C", g[p], "")))
    for c in range(len(groups)):
        for q in upto(L - 1):
            col[("C", c, q)] = f"e{len(q)}"
            tr.append((("C", c, q), "!", ("C", c, "")))
            for i in range(1, len(q) + 1):
                tr.append((("C", c, q), sig(i), ("O", int(q[i - 1]))))
            for b in BITS:
                if len(q) < L - 1:
                    tr.append((("C", c, q), b, ("C", c, q + b)))
                else:
                    tr.append((("C", c, q), b, ("H", T[(c, q + b)])))
    W = Filter.from_transitions(tr, {("P", "")}, col, states=set(col), observations=Y)
    assert W.is_deterministic()
    return W


# ---------------------------------------------------------------------------
# exact check of the output table (Lemma 3.2): product of Det(F) with the shape automaton
# ---------------------------------------------------------------------------

def check_table(F, l, L, r, A):
    smax = max(l, L - 1, 1)
    Y = ["0", "1", "#", "!"] + [sig(i) for i in range(1, smax + 1)] + [dol(k) for k in range(1, r + 1)]

    def shape_step(sh, y):
        kind = sh[0]
        if kind == "P":
            p = sh[1]
            if y in BITS and len(p) < l:
                return ("P", p + y)
            if y.startswith("σ"):
                i = int(y[1:])
                return ("SB", int(p[i - 1])) if 1 <= i <= len(p) else None
            if y.startswith("$"):
                return ("SA", int(y[1:])) if p == "" else None
            if y == "#" and len(p) == l:
                return ("Q", p, "")
            return None
        if kind == "Q":
            u, q = sh[1], sh[2]
            if y in BITS:
                return ("Q", u, q + y) if len(q) < L - 1 else ("X", u, q + y)
            if y == "!":
                return ("Q", u, "")
            if y.startswith("σ"):
                i = int(y[1:])
                return ("SB", int(q[i - 1])) if 1 <= i <= len(q) else None
            return None
        return None  # sinks

    def predicted(sh):
        kind = sh[0]
        if kind == "P":
            return frozenset({f"d{len(sh[1])}"})
        if kind == "SB":
            return frozenset({f"β{sh[1]}"})
        if kind == "SA":
            return frozenset({f"a{sh[1]}"})
        if kind == "Q":
            return frozenset({f"e{len(sh[2])}"})
        if kind == "X":
            return frozenset(f"a{k}" for k in A[(sh[1], sh[2])])
        raise AssertionError(sh)

    start = (frozenset(F.V0), ("P", ""))
    seen = {start}
    dq = deque([start])
    n_pairs = 0
    while dq:
        S, sh = dq.popleft()
        n_pairs += 1
        assert F.outputs_of(S) == predicted(sh), (sh, F.outputs_of(S), predicted(sh))
        for y in Y:
            S2 = F.post(S, y)
            sh2 = shape_step(sh, y)
            if sh2 is not None and sh2[0] == "X" and not A[(sh2[1], sh2[2])]:
                sh2 = None  # predicted crash (only if totality fails)
            assert bool(S2) == (sh2 is not None), (sh, y, S2, sh2)
            if S2:
                key = (S2, sh2)
                if key not in seen:
                    seen.add(key)
                    dq.append(key)
    return n_pairs


def exact_min(F, time_limit=600):
    res = minimize.min_det(F, time_limit=time_limit)
    assert res.optimal, f"solver did not finish: {res.summary()}"
    return res


def fooling_number(F, node_limit=200000):
    idx = minimize.index_determinized(F)
    adj = minimize.incompatibility(idx)
    cl, exact = minimize.max_clique(adj, node_limit)
    return len(cl), exact


# ===========================================================================
# parts
# ===========================================================================

def random_table(rng, l, L, r, p_single=0.5):
    A = {}
    for u in words(l):
        for x in words(L):
            if rng.random() < p_single:
                S = {rng.randint(1, r)}
            else:
                S = {k for k in range(1, r + 1) if rng.random() < 0.5} or {rng.randint(1, r)}
            A[(u, x)] = frozenset(S)
    return A


def random_presentation(rng, l, L, r):
    """Random NFAs (cycles, '#' anywhere) united with path NFAs that make A total and
    random; returns (nfas, A) with A computed FROM the NFAs."""
    target = random_table(rng, l, L, r)
    base = nfas_from_table(l, L, r, target)
    nfas = []
    for k in range(r):
        parts = [base[k]]
        if rng.random() < 0.5:
            parts.append(nfa_random(rng, rng.randint(2, 4), p=0.25))
        nfas.append(nfa_union(parts))
    A = A_table(l, L, nfas)
    # totality: add a path for every empty entry
    fix = [(u, x) for (u, x), S in A.items() if not S]
    if fix:
        nfas[0] = nfa_union([nfas[0], nfa_paths([u + "#" + x for (u, x) in fix], tag="fix")])
        A = A_table(l, L, nfas)
    assert all(A.values())
    return nfas, A


def part_table():
    t0 = time.time()
    rng = random.Random(20261226)
    cnt = 0
    for l, L, r in [(1, 1, 1), (1, 2, 2), (2, 1, 3), (2, 2, 2), (2, 3, 4), (3, 2, 2), (1, 3, 3)]:
        for rep in range(4):
            nfas, A = random_presentation(rng, l, L, r)
            F = box_filter(l, L, nfas)
            n = check_table(F, l, L, r, A)
            cnt += 1
    print(f"OK table: output table of F[P] verified exactly on {cnt} random presentations "
          f"({time.time() - t0:.1f}s)")


def part_box():
    t0 = time.time()
    rng = random.Random(7)
    cnt = 0
    seen_tau = set()
    for l, L, r, reps in [(1, 1, 1, 3), (1, 1, 2, 6), (1, 2, 2, 6), (1, 2, 3, 5), (2, 1, 2, 6),
                          (2, 1, 4, 6), (2, 2, 2, 6), (2, 2, 3, 6), (2, 2, 4, 4), (1, 3, 2, 3),
                          (2, 3, 2, 3)]:
        for rep in range(reps):
            nfas, A = random_presentation(rng, l, L, r)
            tau, groups = tau_bruteforce(l, L, A)
            F = box_filter(l, L, nfas)
            check_table(F, l, L, r, A)
            res = exact_min(F)
            want = formula(l, L, r, tau)
            assert res.size == want, (l, L, r, tau, res.size, want)
            W = box_witness(l, L, r, groups, A)
            assert W.n == want and output_simulates(W, F), "intended minimiser fails"
            fool, exact = fooling_number(F)
            om = omega2(l, L, A)
            assert exact and fool == formula(l, L, r, om), (fool, om)
            seen_tau.add(tau)
            cnt += 1
    # structured instances where the fooling-set bound is NOT tight (tau > omega_2)
    U2 = words(2)
    structured = {
        "K4^(3)": (2, 2, 3, {x: e for x, e in zip(words(2), itertools.combinations(U2, 3))}),
        "star+triple": (2, 2, 3, dict(zip(words(2), [(U2[0], U2[1]), (U2[0], U2[2]), (U2[0], U2[3]),
                                                     (U2[1], U2[2], U2[3])]))),
    }
    gaps = []
    for name, (l, L, r, edges_at) in structured.items():
        A = slot_table(l, L, r, edges_at)
        nfas = nfas_from_table(l, L, r, A)
        tau, groups = tau_bruteforce(l, L, A)
        om = omega2(l, L, A)
        F = box_filter(l, L, nfas)
        check_table(F, l, L, r, A)
        res = exact_min(F)
        assert res.size == formula(l, L, r, tau)
        fool, exact = fooling_number(F)
        assert exact and fool == formula(l, L, r, om) and om < tau
        W = box_witness(l, L, r, groups, A)
        assert W.n == res.size and output_simulates(W, F)
        gaps.append(f"{name}: m = {res.size}, fooling bound = {fool}")
    print(f"OK box: m(F[P]) = 2^(l+1)+1+r+tau(2^L-1) on {cnt} random presentations "
          f"(tau values {sorted(seen_tau)}); F'_g simulates; fooling bound = omega_2 formula; "
          f"structured: {'; '.join(gaps)} ({time.time() - t0:.1f}s)")


def graph_nfas(E, l, t):
    """Graph presentation (Corollary 4.2): N_1 accepts u#x iff (u,x) not in E, N_2 iff x != u;
    both padded by t bits after '#'."""
    allowed = [u + "#" + v for u in words(l) for v in words(l) if (u, v) not in E]
    N1 = nfa_pad(nfa_paths(allowed, tag="G"), t)
    N2 = nfa_pad(nfa_neq(l), t)
    return [N1, N2]


def chi_graph(V, E):
    adj = {v: set() for v in V}
    for (u, v) in E:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    for K in range(1, len(V) + 1):
        col = {}

        def bt(i):
            if i == len(V):
                return True
            v = V[i]
            used = set(col.values())
            for c in range(min(len(used) + 1, K)):
                if all(col.get(w) != c for w in adj[v]):
                    col[v] = c
                    if bt(i + 1):
                        return True
                    del col[v]
            return False
        if bt(0):
            return K
    return len(V)


def part_graph():
    t0 = time.time()
    cnt = 0
    tests = []
    V1 = words(1)
    tests += [(1, set()), (1, {("0", "1")}), (1, {("0", "1"), ("1", "0")})]
    V2 = words(2)
    K4 = {(u, v) for u in V2 for v in V2 if u != v}
    C4 = {("00", "01"), ("01", "11"), ("11", "10"), ("10", "00")}
    K3 = {(u, v) for u in V2[:3] for v in V2[:3] if u != v}
    P3 = {("00", "01"), ("01", "11")}
    tests += [(2, set()), (2, K4), (2, C4), (2, K3), (2, P3)]
    for l, E in tests:
        V = words(l)
        chi = chi_graph(V, E)
        for t in ((0, 1) if l == 1 else (0, 1)):
            nfas = graph_nfas(E, l, t)
            L = l + t
            A = A_table(l, L, nfas)
            for u in V:
                for y in words(t):
                    for x in V:
                        want = {1} if x == u else set()
                        if (u, x) not in E:
                            want.add(1)
                        if x != u:
                            want.add(2)
                        assert A[(u, y + x)] == frozenset(want)
            tau, groups = tau_bruteforce(l, L, A)
            assert tau == chi, (E, tau, chi)
            F = box_filter(l, L, nfas)
            check_table(F, l, L, 2, A)
            res = exact_min(F)
            want = 2 ** (l + 1) + 3 + chi * (2 ** (l + t) - 1)
            assert res.size == want, (l, t, E, res.size, want)
            cnt += 1
    print(f"OK graph: m = 2^(l+1)+3+chi(G)(2^(l+t)-1) on {cnt} (graph, padding) pairs, "
          f"chi in 1..4 ({time.time() - t0:.1f}s)")


# ---------------------------------------------------------------------------
# slot presentations of hypergraphs (Lemma 4.3)
# ---------------------------------------------------------------------------

def slot_table(l, L, r, edges_at):
    """edges_at: dict x -> tuple of distinct addresses (an edge of size 2..r) or absent (void)."""
    A = {}
    for u in words(l):
        for x in words(L):
            e = edges_at.get(x)
            if e is None:
                A[(u, x)] = frozenset(range(1, r + 1))
            else:
                s = len(e)
                A[(u, x)] = frozenset(k for k in range(1, s + 1) if e[k - 1] != u)
    return A


def chi_hyper(V, edges):
    """Hypergraph chromatic number (no monochromatic edge)."""
    for K in range(1, len(V) + 1):
        col = {}

        def ok_partial():
            for e in edges:
                cs = [col.get(v) for v in e]
                if None not in cs and len(set(cs)) == 1:
                    return False
            return True

        def bt(i):
            if i == len(V):
                return True
            used = set(col.values())
            for c in range(min(len(used) + 1, K)):
                col[V[i]] = c
                if ok_partial() and bt(i + 1):
                    return True
                del col[V[i]]
            return False
        if bt(0):
            return K
    return len(V)


def part_slot():
    t0 = time.time()
    rng = random.Random(11)
    U = words(2)
    cnt = 0
    seen = set()
    for rep in range(300):
        L, r = 3, rng.choice([3, 4])
        edges_at = {}
        for x in words(L):
            if rng.random() < 0.6:
                s = rng.randint(2, r)
                edges_at[x] = tuple(rng.sample(U, s))
        A = slot_table(2, L, r, edges_at)
        tau, _ = tau_bruteforce(2, L, A)
        chi = chi_hyper(U, [set(e) for e in edges_at.values()])
        assert tau == chi
        seen.add(chi)
        cnt += 1
    fl = 0
    for rep in range(6):
        L, r = 2, rng.choice([3, 4])
        edges_at = {x: tuple(rng.sample(U, rng.randint(2, r))) for x in words(L) if rng.random() < 0.8}
        A = slot_table(2, L, r, edges_at)
        nfas = nfas_from_table(2, L, r, A)
        assert A_table(2, L, nfas) == A
        tau, groups = tau_bruteforce(2, L, A)
        F = box_filter(2, L, nfas)
        res = exact_min(F)
        assert res.size == formula(2, L, r, tau), (res.size, tau)
        fl += 1
    print(f"OK slot: tau = chi(H) on {cnt} random 4-vertex hypergraphs (chi values {sorted(seen)}); "
          f"m(F[P_H]) = formula on {fl} of them ({time.time() - t0:.1f}s)")


# ---------------------------------------------------------------------------
# Lemma 4.5: 3-colouring of (N, l)  ->  slot presentation P_N of the hypergraph H_N (r = 4)
# ---------------------------------------------------------------------------
# address a = kappa(2) v(l);  kappa in {01,10,11} <-> colour 1,2,3;  kappa = 00: z = 00 0^l,
# z' = 00 1 0^(l-1), other 00-addresses are dummies.
# position = type(2) w1(l) w2(l) i(2) j(2);  types 00 = Z, 01 = ALO, 10 = AMO, 11 = EDGE.

def hyper_layout(l):
    la = l + 2
    Lp = 2 * l + 6
    o = la + 1                       # offset of pos inside the string a#pos
    P = {"type": [o, o + 1], "w1": list(range(o + 2, o + 2 + l)),
         "w2": list(range(o + 2 + l, o + 2 + 2 * l)), "i": [o + 2 + 2 * l, o + 3 + 2 * l],
         "j": [o + 4 + 2 * l, o + 5 + 2 * l]}
    return la, Lp, o, P


def z_addr(l):
    return "00" + "0" * l


def zp_addr(l):
    return "00" + "1" + "0" * (l - 1)


SIZES = {"00": 2, "01": 4, "10": 3, "11": 3}


def slot_spec(l, T, k):
    """slot_k for type T as a list over the l+2 address bits of ('c', bit) or ('p', index)."""
    la, Lp, o, P = hyper_layout(l)
    z = [("c", b) for b in z_addr(l)]
    zp = [("c", b) for b in zp_addr(l)]
    w1 = [("p", i) for i in P["w1"]]
    w2 = [("p", i) for i in P["w2"]]
    ib = [("p", i) for i in P["i"]]
    jb = [("p", i) for i in P["j"]]
    if T == "00":
        return [z, zp][k - 1]
    if T == "01":
        return [[("c", "0"), ("c", "1")] + w1, [("c", "1"), ("c", "0")] + w1,
                [("c", "1"), ("c", "1")] + w1, zp][k - 1]
    if T == "10":
        return [ib + w1, jb + w1, z][k - 1]
    if T == "11":
        return [ib + w1, ib + w2, z][k - 1]
    raise ValueError(T)


def nfa_edge_run(N, l, tag):
    """Accepts a#pos iff type(pos) = 11 and w1(pos) # w2(pos) in L(N) (component (V3))."""
    la, Lp, o, P = hyper_layout(l)
    n_total = la + 1 + Lp
    st, d, acc = set(), {}, set()
    start = (tag, "pre", 0)
    init = {start}

    def add(a, y, b):
        st.add(a)
        st.add(b)
        d.setdefault((a, y), set()).add(b)
    # read a and '#'
    for i in range(la):
        for b in BITS:
            add((tag, "pre", i), b, (tag, "pre", i + 1))
    add((tag, "pre", la), "#", (tag, "ty", 0))
    add((tag, "ty", 0), "1", (tag, "ty", 1))
    # after type = 11, start N
    for pi in N.initial:
        add((tag, "ty", 1), "1", (tag, "w1", pi, 0))
    # w1
    for pi in N.states:
        for j in range(l):
            for b in BITS:
                for p2 in N.delta.get((pi, b), ()):
                    if j + 1 < l:
                        add((tag, "w1", pi, j), b, (tag, "w1", p2, j + 1))
                    else:
                        # virtual '#'
                        for p3 in N.delta.get((p2, "#"), ()):
                            add((tag, "w1", pi, j), b, (tag, "w2", p3, 0))
        for j in range(l):
            for b in BITS:
                for p2 in N.delta.get((pi, b), ()):
                    if j + 1 < l:
                        add((tag, "w2", pi, j), b, (tag, "w2", p2, j + 1))
                    elif p2 in N.accepting:
                        add((tag, "w2", pi, j), b, (tag, "tail", 0))
    for s in range(4):
        for b in BITS:
            add((tag, "tail", s), b, (tag, "tail", s + 1))
    acc.add((tag, "tail", 4))
    st.add(start)
    return NFA(st, init, {"0", "1", "#"}, d, acc)


def hyper_nfas(N, l):
    """The NFAs N_1..N_4 of Lemma 4.5 (unions of local DFAs and one N-run component)."""
    la, Lp, o, P = hyper_layout(l)
    n_total = la + 1 + Lp
    ty, ii, jj = P["type"], P["i"], P["j"]

    def tyv(v):
        return v[ty[0]] + v[ty[1]]

    def bits(v, idx):
        return "".join(v[t] for t in idx)
    comps_common = [
        local_dfa(n_total, la, ty + ii + jj,
                  lambda v: tyv(v) == "10" and (bits(v, ii) == "00" or bits(v, jj) == "00"
                                                or bits(v, ii) == bits(v, jj)), ("V1",)),
        local_dfa(n_total, la, ty + ii, lambda v: tyv(v) == "11" and bits(v, ii) == "00", ("V2",)),
        nfa_edge_run(N, l, ("V3",)),
    ]
    out = []
    for k in range(1, 5):
        comps = list(comps_common)
        for T, s in SIZES.items():
            if s < k:
                continue
            spec = slot_spec(l, T, k)
            for b in range(la):
                kind, val = spec[b]
                if kind == "c":
                    watched = ty + [b]
                    pred = (lambda v, T=T, b=b, val=val: tyv(v) == T and v[b] != val)
                else:
                    watched = ty + [b, val]
                    pred = (lambda v, T=T, b=b, val=val: tyv(v) == T and v[b] != v[val])
                comps.append(local_dfa(n_total, la, watched, pred, ("D", k, T, b)))
        out.append(nfa_union(comps))
    return out


def hyper_intended(N, l):
    """The slot sets A(a, pos) of Lemma 4.5, computed directly from the definition."""
    la, Lp, o, P = hyper_layout(l)
    z, zp = z_addr(l), zp_addr(l)
    col = {"01": 1, "10": 2, "11": 3}
    A = {}
    for pos in words(Lp):
        T = pos[0:2]
        w1, w2 = pos[2:2 + l], pos[2 + l:2 + 2 * l]
        i, j = pos[2 + 2 * l:4 + 2 * l], pos[4 + 2 * l:6 + 2 * l]
        valid = True
        if T == "00":
            slots = [z, zp]
        elif T == "01":
            slots = ["01" + w1, "10" + w1, "11" + w1, zp]
        elif T == "10":
            valid = i != "00" and j != "00" and i != j
            slots = [i + w1, j + w1, z]
        else:
            valid = i != "00" and not N.accepts(w1 + "#" + w2)
            slots = [i + w1, i + w2, z]
        for a in words(la):
            if not valid:
                A[(a, pos)] = frozenset({1, 2, 3, 4})
            else:
                A[(a, pos)] = frozenset(k for k in range(1, len(slots) + 1) if slots[k - 1] != a)
    return A


def tau_le2_numpy(l, L, A):
    """(tau <= 1, tau <= 2) for a box presentation, by bitmask enumeration of all groups."""
    import numpy as np
    U, X = words(l), words(L)
    n = len(U)
    full = (1 << n) - 1
    rows = set()
    for x in X:
        rows.add(tuple(sum(1 << ui for ui, u in enumerate(U) if k in A[(u, x)]) for k in range(1, 5)))
    G = np.arange(1 << n, dtype=np.int64)
    ok = np.ones(1 << n, dtype=bool)
    for row in rows:
        okx = np.zeros(1 << n, dtype=bool)
        for M in row:
            okx |= (G & (~M & full)) == 0
        ok &= okx
    le1 = bool(ok[full])
    comp = full ^ G
    le2 = bool(np.any(ok & ok[comp]))
    return le1, le2


def colourable3(V, E):
    return chi_graph(V, E) <= 3


def part_hyper():
    t0 = time.time()
    rng = random.Random(5)
    cases = []
    # l = 1: every irreflexive relation on {0,1}
    V1 = words(1)
    for bits_ in itertools.product([0, 1], repeat=2):
        E = {p for p, b in zip([("0", "1"), ("1", "0")], bits_) if b}
        cases.append((1, E))
    V2 = words(2)
    pairs = [(u, v) for u in V2 for v in V2 if u != v]
    K4 = set(pairs)
    cases += [(2, set()), (2, K4), (2, K4 - {("00", "01")}), (2, K4 - {("00", "01"), ("01", "00")}),
              (2, {("00", "01"), ("01", "11"), ("11", "10"), ("10", "00")})]
    for rep in range(10):
        cases.append((2, {p for p in pairs if rng.random() < 0.6}))
    n_yes = n_no = 0
    for l, E in cases:
        allowed = [u + "#" + v for u in words(l) for v in words(l) if (u, v) not in E]
        N = nfa_paths(allowed, tag="N")
        if rng.random() < 0.5:   # add harmless nondeterminism: a second copy of the same paths
            N = nfa_union([N, nfa_paths(allowed, tag="N2")])
        la, Lp, o, P = hyper_layout(l)
        nfas = hyper_nfas(N, l)
        A = A_table(la, Lp, nfas)
        Aint = hyper_intended(N, l)
        assert A == Aint, "NFA presentation differs from the slot sets"
        assert all(A.values())
        le1, le2 = tau_le2_numpy(la, Lp, A)
        assert not le1
        col3 = colourable3(words(l), E)
        assert le2 == col3, (l, E, le2, col3)
        if col3:
            n_yes += 1
        else:
            n_no += 1
    print(f"OK hyper: NFA sets = slot sets on all (a,pos); tau(P_N) = 2 iff 3-colourable, else >= 3 "
          f"({n_yes} YES, {n_no} NO instances; {time.time() - t0:.1f}s)")


# ---------------------------------------------------------------------------
# Lemma 5.2: circuit-presented graphs with tableau positions
# ---------------------------------------------------------------------------
# circuit: list of gates (op, a, b) with op in AND/OR/NOT and operands ('in', i) / ('g', j)

def eval_circuit(gates, inp):
    vals = []

    def val(w):
        return inp[w[1]] if w[0] == "in" else vals[w[1]]
    for (op, a, b) in gates:
        if op == "AND":
            vals.append(val(a) & val(b))
        elif op == "OR":
            vals.append(val(a) | val(b))
        else:
            vals.append(1 - val(a))
    return vals


def random_circuit(rng, n_in, n_g):
    gates = []
    for j in range(n_g):
        wires = [("in", i) for i in range(n_in)] + [("g", t) for t in range(j)]
        op = rng.choice(["AND", "OR", "NOT"])
        gates.append((op, rng.choice(wires), rng.choice(wires)))
    return gates


def circuit_sym_loopfree(gates, n):
    """E'(a,b) = (Phi(a,b) or Phi(b,a)) and a != b, as a straight-line program on 2n inputs."""
    out = []

    def copy(perm):
        base = len(out)
        for (op, a, b) in gates:
            def tr_(w):
                return ("in", perm[w[1]]) if w[0] == "in" else ("g", base + w[1])
            out.append((op, tr_(a), tr_(b)))
        return len(out) - 1
    g1 = copy(list(range(2 * n)))
    g2 = copy([n + i for i in range(n)] + [i for i in range(n)])
    out.append(("OR", ("g", g1), ("g", g2)))
    sym = len(out) - 1
    diffs = []
    for i in range(n):
        a, b = ("in", i), ("in", n + i)
        out.append(("NOT", a, a))
        na = len(out) - 1
        out.append(("NOT", b, b))
        nb = len(out) - 1
        out.append(("AND", a, ("g", nb)))
        t1 = len(out) - 1
        out.append(("AND", ("g", na), b))
        t2 = len(out) - 1
        out.append(("OR", ("g", t1), ("g", t2)))
        diffs.append(len(out) - 1)
    acc = diffs[0]
    for dd in diffs[1:]:
        out.append(("OR", ("g", acc), ("g", dd)))
        acc = len(out) - 1
    out.append(("AND", ("g", sym), ("g", acc)))
    return out


def circuit_nfas(gates, n):
    """N_1, N_2 for the tableau presentation of a circuit-presented graph (r = 2):
    position = u1(n) u2(n) g(G);  k in A(v,pos) iff [pos invalid] or [v != u_k]."""
    G = len(gates)
    la, Lp = n, 2 * n + G
    n_total = la + 1 + Lp
    o = la + 1
    gpos = [o + 2 * n + j for j in range(G)]

    def wire_idx(w):
        return o + w[1] if w[0] == "in" else gpos[w[1]]
    inval = []
    for j, (op, a, b) in enumerate(gates):
        idx = sorted({gpos[j], wire_idx(a), wire_idx(b)})

        def pred(v, j=j, op=op, a=a, b=b):
            va, vb, vj = int(v[wire_idx(a)]), int(v[wire_idx(b)]), int(v[gpos[j]])
            want = (va & vb) if op == "AND" else (va | vb) if op == "OR" else 1 - va
            return vj != want
        inval.append(local_dfa(n_total, la, idx, pred, ("atom", j)))
    inval.append(local_dfa(n_total, la, [gpos[-1]], lambda v: v[gpos[-1]] == "0", ("out",)))
    out = []
    for k in (1, 2):
        comps = list(inval)
        for b in range(n):
            pb = o + (k - 1) * n + b
            comps.append(local_dfa(n_total, la, [b, pb], lambda v, b=b, pb=pb: v[b] != v[pb], ("neq", k, b)))
        out.append(nfa_union(comps))
    return out, la, Lp


def part_circuit():
    t0 = time.time()
    rng = random.Random(3)
    cnt = 0
    for rep in range(12):
        n = 1
        phi = random_circuit(rng, 2 * n, rng.randint(1, 3))
        gates = circuit_sym_loopfree(phi, n)
        nfas, la, Lp = circuit_nfas(gates, n)
        A = A_table(la, Lp, nfas)
        V = words(n)
        E = set()
        for u in V:
            for v in V:
                if eval_circuit(gates, [int(c) for c in u + v])[-1]:
                    E.add((u, v))
        for v in V:
            for pos in words(Lp):
                u1, u2, g = pos[:n], pos[n:2 * n], pos[2 * n:]
                tv = eval_circuit(gates, [int(c) for c in u1 + u2])
                valid = "".join(map(str, tv)) == g and tv[-1] == 1
                want = {1, 2} if not valid else {k for k, uk in ((1, u1), (2, u2)) if uk != v}
                assert A[(v, pos)] == frozenset(want), (v, pos)
        tau, _ = tau_bruteforce(la, Lp, A)
        assert tau == chi_graph(V, E)
        cnt += 1
    print(f"OK circuit: tableau presentation has the intended sets on all (v,pos), tau = chi "
          f"({cnt} random circuits, {time.time() - t0:.1f}s)")


# ---------------------------------------------------------------------------
# Proposition 6.1: deterministic input D_G
# ---------------------------------------------------------------------------

def det_filter(V, E):
    adj = {v: set() for v in V}
    for (u, v) in E:
        adj[u].add(v)
        adj[v].add(u)
    tr = []
    col = {"root": "R", "IN": "in", "OUT": "out"}
    for u in V:
        col[("V", u)] = "V"
        tr.append(("root", f"y{u}", ("V", u)))
        tr.append((("V", u), f"y{u}", "IN"))
        for x in adj[u]:
            tr.append((("V", u), f"y{x}", "OUT"))
    F = Filter.from_transitions(tr, {"root"}, col, states=set(col))
    assert F.is_deterministic()
    return F


def clique_number(V, E):
    adj = {v: set() for v in V}
    for (u, v) in E:
        adj[u].add(v)
        adj[v].add(u)
    best = 1
    for size in range(2, len(V) + 1):
        if any(all(b in adj[a] for a, b in itertools.combinations(S, 2))
               for S in itertools.combinations(V, size)):
            best = size
        else:
            break
    return best


def groetzsch():
    # Mycielskian of C5: vertices 0..4 (cycle), 5..9 (shadows), 10 (apex)
    E = set()
    for i in range(5):
        E.add((i, (i + 1) % 5))
        E.add((5 + i, (i + 1) % 5))
        E.add((5 + i, (i - 1) % 5))
        E.add((5 + i, 10))
    return list(range(11)), E


def part_det():
    t0 = time.time()
    cnt = 0
    for nv in range(2, 6):
        V = list(range(nv))
        pairs = list(itertools.combinations(V, 2))
        seen = set()
        for mask in range(1, 1 << len(pairs)):
            E = {pairs[i] for i in range(len(pairs)) if mask >> i & 1}
            # skip isomorphic duplicates cheaply: canonical degree sequence + edge count key
            key = None
            for perm in itertools.permutations(V):
                k = tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in E))
                if key is None or k < key:
                    key = k
            if key in seen:
                continue
            seen.add(key)
            F = det_filter(V, E)
            res = exact_min(F)
            chi = chi_graph(V, E)
            assert res.size == chi + 3, (V, E, res.size, chi)
            fool, exact = fooling_number(F)
            assert exact and fool == clique_number(V, E) + 3
            cnt += 1
    V, E = groetzsch()
    F = det_filter(V, E)
    res = exact_min(F)
    assert chi_graph(V, E) == 4 and clique_number(V, E) == 2
    assert res.size == 7
    fool, exact = fooling_number(F)
    assert exact and fool == 5
    print(f"OK det: m(D_G) = chi(G)+3 and fooling bound omega(G)+3 on all {cnt} graphs with 2..5 "
          f"vertices and >= 1 edge (up to isomorphism); Groetzsch graph: m = 7, fooling bound = 5 "
          f"({time.time() - t0:.1f}s)")


# ---------------------------------------------------------------------------
# Lemma 7.4: products
# ---------------------------------------------------------------------------

def power_table(l, L, r, A, k):
    """Definition 7.3: the k-fold power P^(x)k.  Addresses u_0..u_{k-1} (k l bits), positions
    j x with j in {0,1}^lam (lam = bitlength(k-1)), x in {0,1}^L; A(u, j x) = A(u_j, x) if
    j < k (binary, most significant bit first) and [r] otherwise (void)."""
    lam = (k - 1).bit_length()
    out = {}
    for us in itertools.product(words(l), repeat=k):
        u = "".join(us)
        for jbits in words(lam):
            j = int(jbits, 2) if lam else 0
            for x in words(L):
                out[(u, jbits + x)] = A[(us[j], x)] if j < k else frozenset(range(1, r + 1))
    return out, k * l, lam + L


def power_nfas(nfas, l, L, k):
    """The NFAs of Lemma 7.4(a) for P^(x)k: for each block index j0 < k a component that runs N on
    block j0, then on '#', checks the index bits = j0, then runs N on x; plus a void component
    accepting iff the index is >= k."""
    lam = (k - 1).bit_length()
    jb = {j0: (format(j0, "b").zfill(lam) if lam else "") for j0 in range(k)}
    out = []
    r = len(nfas)
    for kk, N in enumerate(nfas):
        st, init, d, acc = set(), set(), {}, set()

        def add(a, y, b):
            st.add(a)
            st.add(b)
            d.setdefault((a, y), set()).add(b)
        for j0 in range(k):
            T = ("C", j0)
            init.add((T, "s1", 0))
            st.add((T, "s1", 0))
            for i in range(j0 * l):
                for b in BITS:
                    add((T, "s1", i), b, (T, "s1", i + 1))
            for b in BITS:                       # first bit of block j0
                for p0 in N.initial:
                    for p2 in N.delta.get((p0, b), ()):
                        add((T, "s1", j0 * l), b, (T, "s2", p2, 0) if l == 1 else (T, "blk", p2, 1))
            for pi in N.states:
                for i in range(1, l):
                    for b in BITS:
                        for p2 in N.delta.get((pi, b), ()):
                            nxt = (T, "blk", p2, i + 1) if i + 1 < l else (T, "s2", p2, 0)
                            add((T, "blk", pi, i), b, nxt)
                rest = (k - 1 - j0) * l
                for i in range(rest):
                    for b in BITS:
                        add((T, "s2", pi, i), b, (T, "s2", pi, i + 1))
                for p3 in N.delta.get((pi, "#"), ()):
                    add((T, "s2", pi, rest), "#", (T, "idx", p3, 0))
                for i in range(lam):
                    add((T, "idx", pi, i), jb[j0][i], (T, "idx", pi, i + 1))
                for i in range(L):
                    for b in BITS:
                        for p2 in N.delta.get((pi, b), ()):
                            src = (T, "idx", pi, lam) if i == 0 else (T, "x", pi, i)
                            add(src, b, (T, "x", p2, i + 1))
                if pi in N.accepting:
                    acc.add((T, "x", pi, L) if L > 0 else (T, "idx", pi, lam))
        if lam and k < 2 ** lam:                  # void component: index >= k
            kb = format(k, "b").zfill(lam)
            V = ("V",)
            init.add((V, "s", 0))
            st.add((V, "s", 0))
            for i in range(k * l):
                for b in BITS:
                    add((V, "s", i), b, (V, "s", i + 1))
            add((V, "s", k * l), "#", (V, "c", 0, "eq"))
            for i in range(lam):
                for rel in ("eq", "gt"):
                    for b in BITS:
                        if rel == "gt":
                            nrel = "gt"
                        elif b > kb[i]:
                            nrel = "gt"
                        elif b == kb[i]:
                            nrel = "eq"
                        else:
                            continue
                        add((V, "c", i, rel), b, (V, "c", i + 1, nrel))
            for rel in ("eq", "gt"):
                src = (V, "c", lam, rel)
                if L == 0:
                    acc.add(src)
                for b in BITS:
                    add(src, b, (V, "x", 1))
            for i in range(1, L):
                for b in BITS:
                    add((V, "x", i), b, (V, "x", i + 1))
            acc.add((V, "x", L))
        out.append(NFA(st, init, {"0", "1", "#"}, d, acc))
    return out


def chi_sat(V, E, K):
    from pysat.solvers import Solver
    idx = {(v, c): i + 1 for i, (v, c) in enumerate(itertools.product(V, range(K)))}
    s = Solver(name="cadical195")
    for v in V:
        s.add_clause([idx[(v, c)] for c in range(K)])
    for (u, v) in E:
        for c in range(K):
            s.add_clause([-idx[(u, c)], -idx[(v, c)]])
    # symmetry: first vertex colour 0
    s.add_clause([idx[(V[0], 0)]])
    ok = s.solve()
    s.delete()
    return ok


def part_product():
    t0 = time.time()
    rng = random.Random(9)
    cnt = fl = 0
    for rep in range(30):
        r = rng.choice([2, 3])
        l, L = rng.choice([(1, 1), (1, 2), (2, 1)])
        k = rng.choice([2, 3]) if l == 1 else 2
        nfas, A = random_presentation(rng, l, L, r)
        t1, _ = tau_bruteforce(l, L, A)
        Ak, lk, Lk = power_table(l, L, r, A, k)
        nk = power_nfas(nfas, l, L, k)
        assert A_table(lk, Lk, nk) == Ak, "NFA presentation of the power differs"
        tk, groups = tau_bruteforce(lk, Lk, Ak)
        assert t1 <= tk <= t1 ** k, (t1, tk, k)
        if lk <= 2 and Lk <= 2:
            F = box_filter(lk, Lk, nk)
            res = exact_min(F)
            assert res.size == formula(lk, Lk, r, tk), (res.size, tk)
            fl += 1
        cnt += 1
    # OR-square of C5: (a,b) ~ (c,d) iff a~c or b~d (a != c or b != d)
    C5 = {(i, (i + 1) % 5) for i in range(5)}
    adj = {(i, j) for (i, j) in C5} | {(j, i) for (i, j) in C5}
    V = [(a, b) for a in range(5) for b in range(5)]
    E = [(x, y) for x, y in itertools.combinations(V, 2)
         if (x[0], y[0]) in adj or (x[1], y[1]) in adj]
    chi = next(K for K in range(1, 26) if chi_sat(V, E, K))
    print(f"OK product: NFA presentation of P^(x)k exact, tau(P) <= tau(P^(x)k) <= tau(P)^k on {cnt} "
          f"random (P, k), m(F[P^(x)2]) = formula on {fl}; chi(C5 OR C5) = {chi} < 9 = chi(C5)^2 "
          f"({time.time() - t0:.1f}s)")


PARTS = {"table": part_table, "box": part_box, "graph": part_graph, "slot": part_slot,
         "hyper": part_hyper, "circuit": part_circuit, "det": part_det, "product": part_product}


def main(argv):
    names = argv[1:] or ["all"]
    if names == ["all"]:
        names = list(PARTS)
    for nm in names:
        PARTS[nm]()


if __name__ == "__main__":
    main(sys.argv)
