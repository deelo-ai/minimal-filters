"""Benchmark instance families (all generated from scratch here, except the repository's
literature gadgets which are imported unchanged).  Every generator is deterministic
given its parameters."""
import itertools
import random
import sys

import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))
from filters import Filter, random_filter  # noqa: E402

# ---------------------------------------------------------------------------
# robotics: global localisation on a floor plan
# ---------------------------------------------------------------------------

MAPS = {
    # '#' wall, letters = room label of a free cell, '*' = beacon cell (room of left neighbour)
    "corridor": ["AAAABBBBCCCC"],
    "two_rooms": [
        "AAA#BBB",
        "AAAABBB",
        "AAA#BBB",
    ],
    "office": [
        "AAA#BBB#CCC",
        "AAAAHHHHCCC",
        "AAA#HHH#CCC",
        "###H###H###",
        "DDDHEEEHFFF",
        "DDD#EEE#FFF",
    ],
    "office_small": [
        "AA#BB",
        "AHHHB",
        "#H#H#",
        "CHHHD",
        "CC#DD",
    ],
    "ring": [
        "AAAAA",
        "A###B",
        "D###B",
        "DCCCB",
    ],
}

DIRS = {"N": (-1, 0), "E": (0, 1), "S": (1, 0), "W": (0, -1)}


def localisation(map_name="two_rooms", slip=False, task="room", start="all", actions="NESW"):
    """Robot on a grid map without compass noise: action d in {N,E,S,W}; if the target
    cell is free the robot moves (with slip=True it may instead overshoot by one more
    cell when that is free too), otherwise it bumps.  Event = (action, 'm'|'b').
    task 'room': c(v) = {room(v)} (union semantics: report a room consistent with the
    history).  task 'hazard': room 'H' cells are {alarm}, cells at Manhattan distance
    >= 2 from H are {ok}, others {alarm, ok}.  start 'all' = global localisation."""
    grid = MAPS[map_name]
    cells = [(r, c) for r, row in enumerate(grid) for c, ch in enumerate(row) if ch != "#"]
    free = set(cells)
    room = {(r, c): grid[r][c] for (r, c) in cells}
    tr = []
    Y = [f"{d}{o}" for d in actions for o in "mb"]
    for (r, c) in cells:
        for d in actions:
            dr, dc = DIRS[d]
            t = (r + dr, c + dc)
            if t in free:
                tr.append(((r, c), d + "m", t))
                t2 = (r + 2 * dr, c + 2 * dc)
                if slip and t2 in free:
                    tr.append(((r, c), d + "m", t2))
            else:
                tr.append(((r, c), d + "b", (r, c)))
    if task == "room":
        col = {v: {room[v]} for v in cells}
        C = sorted(set(room.values()))
    elif task.startswith("in:"):
        R = task[3:]
        col = {v: {"in" if room[v] in R else "out"} for v in cells}
        C = ["in", "out"]
    else:
        haz = [v for v in cells if room[v] == "H"]
        col = {}
        for v in cells:
            dmin = min(abs(v[0] - h[0]) + abs(v[1] - h[1]) for h in haz)
            col[v] = {"alarm"} if dmin == 0 else ({"ok"} if dmin >= 2 else {"alarm", "ok"})
        C = ["alarm", "ok"]
    if start == "all":
        V0 = cells
    elif isinstance(start, str) and start.startswith("cell"):
        V0 = [cells[int(start[4:])]]
    else:
        V0 = [v for v in cells if room[v] == start]
    return Filter.from_transitions(tr, V0, col, states=cells, observations=Y, colour_set=C)


# ---------------------------------------------------------------------------
# robotics: anonymous beam sensors (Tovar-LaValle style), Fig. 1 of ZS22 generalised
# ---------------------------------------------------------------------------

def ring_agents(m=3, agents=2, task="together", V0="distinct"):
    """agents move in a ring of m sectors; between sector i and i+1 there is a beam
    b_i that fires when ANY agent crosses it (identity and direction unobserved).
    State = tuple of sectors.  task 'together': red iff agents 0 and 1 share a sector;
    task 'count0': colour = number of agents in sector 0.
    V0 'distinct' = all configurations with pairwise distinct sectors."""
    states = list(itertools.product(range(m), repeat=agents))
    tr = []
    for s in states:
        for i in range(agents):
            for b in range(m):
                ends = (b, (b + 1) % m)
                if s[i] in ends:
                    t = list(s)
                    t[i] = ends[1] if s[i] == ends[0] else ends[0]
                    tr.append((s, f"b{b}", tuple(t)))
    if task == "together":
        col = {s: {"red" if s[0] == s[1] else "cyan"} for s in states}
    else:
        col = {s: {f"n{sum(1 for x in s if x == 0)}"} for s in states}
    if V0 == "distinct":
        V0s = [s for s in states if len(set(s)) == len(s)]
    else:
        V0s = [tuple(range(agents))]
    C = sorted({o for v in col.values() for o in v})
    return Filter.from_transitions(tr, V0s, col, states=states,
                                   observations=[f"b{b}" for b in range(m)], colour_set=C)


# ---------------------------------------------------------------------------
# random filters with large minima (lab generator, as in the paper's E2)
# ---------------------------------------------------------------------------

def random_e2(n, seed):
    rng = random.Random(1000 * n + seed)
    return random_filter(n, ("a", "b"), ("r", "g", "b"), p_edge=0.5, p_branch=0.35,
                         n_initial=2, p_multi=0.3, max_colours=2, rng=rng)


def random_sparse(n, seed, colours=2, branch=0.25):
    """Random NFA-like filter, 2 symbols, about 1.3 successors per (vertex, symbol),
    single colours: subset construction typically large."""
    rng = random.Random(77 * n + seed)
    tr = []
    for v in range(n):
        for a in "ab":
            tr.append((v, a, rng.randrange(n)))
            if rng.random() < branch:
                tr.append((v, a, rng.randrange(n)))
    col = {v: {f"c{rng.randrange(colours)}"} for v in range(n)}
    return Filter.from_transitions(tr, [0], col, states=range(n), observations="ab",
                                   colour_set=[f"c{i}" for i in range(colours)])


def last_symbol_family(m, colours="parity"):
    """'Which symbol was m positions ago?'  NFA with m+1 states, det 2^m; the
    minimal DFA needs 2^m states (classical).  Output colour of the guessing branch."""
    tr = [(0, "a", 0), (0, "b", 0), (0, "a", ("x", 1))]
    for i in range(1, m):
        for a in "ab":
            tr.append((("x", i), a, ("x", i + 1)))
    states = [0] + [("x", i) for i in range(1, m + 1)]
    col = {0: {"no"}, **{("x", i): {"no"} for i in range(1, m)}, ("x", m): {"yes"}}
    return Filter.from_transitions(tr, [0], col, states=states, observations="ab",
                                   colour_set=["no", "yes"])


def lit_and_paper():
    from gadgets import (construction13, fig1_two_agents, fig2_filter, fig3a_filter, fig3b_filter)
    from common import shift_register_filter
    out = {
        "ZS22 Fig.1 V0={01,10}": fig1_two_agents(),
        "ZS22 Fig.1 V0={01}": fig1_two_agents(("01",)),
        "ZS22 Fig.2 m=8": fig2_filter(8),
        "ZS22 Fig.3a": fig3a_filter(),
        "ZS22 Fig.3b": fig3b_filter(),
    }
    for r in (2, 3, 4):
        out[f"Construction 13 r={r}"] = construction13(r)
    for m in (3, 4, 5, 6):
        out[f"shift register m={m}"] = shift_register_filter(m)
    return out


# ---------------------------------------------------------------------------
# multiple-hypothesis filters (genuine union semantics, huge determinisation)
# ---------------------------------------------------------------------------

def _random_sensor(rng, n, Ys, p_branch, p_edge=0.85):
    """random partial NFA (language restriction + nondeterminism)."""
    tr = []
    for v in range(n):
        for a in Ys:
            if rng.random() < p_edge:
                tr.append((v, a, rng.randrange(n)))
                while rng.random() < p_branch:
                    tr.append((v, a, rng.randrange(n)))
    return tr


def hypotheses(r=2, m_world=4, n_sensor=12, seed=0, Ys=("a", "b"), colours=("r", "g", "b"),
               p_branch=0.3, p_multi=0.3):
    """The robot does not know which of r hypotheses (environment / dynamics models)
    holds.  Hypothesis i = (world DFA M_i with colour sets, sensor NFA N_i); vertices
    (i, q, p) with q in M_i, p in N_i, coloured c_i(q); all initial pairs initial.  An
    output is acceptable iff it is correct under SOME hypothesis consistent with the
    observations (union semantics).  det(F) contains the subset construction of every
    N_i, so it is large, while the minimum is at most prod_i |M_i| * 2^r (track all)."""
    rng = random.Random(seed * 7919 + 13 * r + m_world * 101 + n_sensor)
    tr, col, V0 = [], {}, []
    for i in range(r):
        M = {(q, a): rng.randrange(m_world) for q in range(m_world) for a in Ys}
        cq = {}
        for q in range(m_world):
            k = 2 if rng.random() < p_multi else 1
            cq[q] = set(rng.sample(list(colours), k))
        N = _random_sensor(rng, n_sensor, Ys, p_branch)
        succN = {}
        for (p, a, p2) in N:
            succN.setdefault((p, a), []).append(p2)
        start = [(i, 0, p) for p in range(min(2, n_sensor))]
        seen = set(start)
        stack = list(start)
        while stack:
            (_, q, p) = v = stack.pop()
            col[v] = cq[q]
            for a in Ys:
                for p2 in succN.get((p, a), ()):
                    w = (i, M[(q, a)], p2)
                    tr.append((v, a, w))
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
        V0 += start
    return Filter.from_transitions(tr, V0, col, states=list(col), observations=list(Ys),
                                   colour_set=list(colours))


# ---------------------------------------------------------------------------
# the paper's NEXP-hardness instances (box filters of graph presentations), built with
# the repository's own generator (supplement/lib/open2_check.py, imported read-only)
# ---------------------------------------------------------------------------

def box_graph(l, t, edges_seed, p=0.5):
    """Box filter F[P] of the graph presentation of a random graph on {0,1}^l with
    padding t.  The paper (Cor. 4.2 of supplement/union-inapprox-base/earlier-notes/open2_approx.md) proves
        min = 2^(l+1) + 3 + chi(G) * (2^(l+t) - 1)."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))
    import open2_check as O
    V = O.words(l)
    rng = random.Random(edges_seed)
    E = set()
    for i, u in enumerate(V):
        for v in V[i + 1:]:
            if rng.random() < p:
                E.add((u, v))
                E.add((v, u))
    chi = O.chi_graph(V, E)
    F = O.box_filter(l, l + t, O.graph_nfas(E, l, t))
    return F, 2 ** (l + 1) + 3 + chi * (2 ** (l + t) - 1), chi


def box_cycle(l, t, n_cycle):
    """Box filter of the graph presentation of the cycle C_n on the first n words of
    {0,1}^l (the remaining words isolated).  chi(C_odd) = 3 > omega = 2, so the
    clique (fooling-set) bound is NOT tight and an exact solver must prove a lower
    bound by search.  min = 2^(l+1) + 3 + chi * (2^(l+t) - 1)."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))
    import open2_check as O
    V = O.words(l)
    E = set()
    for i in range(n_cycle):
        u, v = V[i], V[(i + 1) % n_cycle]
        E.add((u, v))
        E.add((v, u))
    chi = O.chi_graph(V, E)
    F = O.box_filter(l, l + t, O.graph_nfas(E, l, t))
    return F, 2 ** (l + 1) + 3 + chi * (2 ** (l + t) - 1), chi


# ---------------------------------------------------------------------------
# task-irrelevant ("nuisance") uncertainty: F = W (x) N with N total
# ---------------------------------------------------------------------------

def random_total_nfa(rng, n, Ys, p_branch=0.5, n_init=2, p_dead=0.0):
    """Every (state, symbol) has >= 1 successor (so N never refutes a string) unless
    p_dead > 0, in which case each (state, symbol) is undefined with probability p_dead
    (a *coupled* nuisance that also restricts the language);
    extra successors with probability p_branch (geometric)."""
    succ = {}
    for p in range(n):
        for a in Ys:
            if p_dead and rng.random() < p_dead:
                succ[(p, a)] = []
                continue
            ts = {rng.randrange(n)}
            while rng.random() < p_branch:
                ts.add(rng.randrange(n))
            succ[(p, a)] = sorted(ts)
    return succ, list(range(min(n_init, n)))


def nuisance(W, n_nuis=12, seed=0, p_branch=0.5, p_dead=0.0):
    """Product of a task filter W with a random TOTAL nuisance NFA N over the same
    observations (e.g. an unobservable internal sensor mode).  Proposition N in
    proof.md: L(W(x)N) = L(W) and C(W(x)N, s) = C(W, s) for all s, hence
    min(W (x) N) = min(W), while the determinisation of the product is typically
    |det W| * |det N| large."""
    rng = random.Random(seed * 1009 + n_nuis)
    Ys = sorted(W.Y, key=repr)
    succ, N0 = random_total_nfa(rng, n_nuis, Ys, p_branch, p_dead=p_dead)
    start = [(w, p) for w in W.V0 for p in N0]
    seen, stack, tr = set(start), list(start), []
    while stack:
        w, p = v = stack.pop()
        for a in Ys:
            for w2 in W.succ(w, a):
                for p2 in succ[(p, a)]:
                    u = (w2, p2)
                    tr.append((v, a, u))
                    if u not in seen:
                        seen.add(u)
                        stack.append(u)
    if not seen:
        raise ValueError("empty product")
    col = {v: W.c[v[0]] for v in seen}
    return Filter.from_transitions(tr, start, col, states=seen, observations=W.Y, colour_set=W.C)


def nuisance_base(name):
    """task filters W used inside the nuisance family (minimum computed separately)."""
    import gadgets as G
    if name == "fig1":
        return G.fig1_two_agents()
    if name == "fig3a":
        return G.fig3a_filter()
    if name.startswith("e2_"):
        _, n, s = name.split("_")
        return random_e2(int(n), int(s))
    if name.startswith("box_"):
        _, l, t, s = name.split("_")
        return box_graph(int(l), int(t), int(s))[0]
    if name.startswith("corr"):
        return localisation("corridor", True, "room")
    raise ValueError(name)


def lemma8_random(n, seed, density=1.3):
    """Lemma 8 of ZS22 (NFA universality -> PFDM-DEC with k = 1) applied to a random
    NFA over {a,b} with n states: min = 1 iff the NFA is universal, else 2."""
    from gadgets import NFA, lemma8_filter
    rng = random.Random(4242 * n + seed)
    delta = {}
    for q in range(n):
        for a in "ab":
            ts = set()
            while rng.random() < density / 2 or not ts and rng.random() < 0.9:
                ts.add(rng.randrange(n))
                if len(ts) > 3:
                    break
            if ts:
                delta[(q, a)] = ts
    acc = {q for q in range(n) if rng.random() < 0.5} or {0}
    A = NFA(states=set(range(n)), initial={0, 1 % n}, alphabet={"a", "b"}, delta=delta, accepting=acc)
    return lemma8_filter(A)


def lit_extra():
    from gadgets import construction13, fig2_filter
    out = {}
    for m in (12, 16, 20):
        out[f"ZS22 Fig.2 m={m}"] = fig2_filter(m)
    out["Construction 13 r=5"] = construction13(5)
    for m in (6, 8, 10):
        out[f"last-symbol m={m}"] = last_symbol_family(m)
    return out
