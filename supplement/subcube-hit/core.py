"""From-scratch tools for SSO filters (track sso-upper).
Filter: n vertices 0..n-1, letters list Y, delta: dict (v,y)->frozenset, col: list of ints
(single colour per vertex; SSO filters only need one), V0: frozenset."""
import itertools, random
from pysat.solvers import Cadical153 as Solver
from pysat.card import CardEnc, EncType

class Filter:
    def __init__(s, n, Y, delta, col, V0):
        s.n, s.Y, s.col, s.V0 = n, list(Y), list(col), frozenset(V0)
        s.d = {k: frozenset(v) for k, v in delta.items() if v}
    def post(s, S, y):
        out = set()
        for v in S: out |= s.d.get((v, y), frozenset())
        return frozenset(out)

def cells(F):
    """reachable non-empty cells of Det(F) and their transitions"""
    seen = {F.V0: 0}; order = [F.V0]; tr = {}
    i = 0
    while i < len(order):
        S = order[i]
        for y in F.Y:
            T = F.post(S, y)
            if T:
                if T not in seen: seen[T] = len(order); order.append(T)
                tr[(seen[S], y)] = seen[T]
        i += 1
    return order, tr

def is_sso(F, order=None):
    if order is None: order, _ = cells(F)
    return all(len({F.col[v] for v in S}) == 1 for S in order)

def bad(F):
    """Bad = least relation containing colour-different pairs, backward closed under
    synchronous transitions (computed on all of V; restricted later)."""
    B = set((u, v) for u in range(F.n) for v in range(F.n) if F.col[u] != F.col[v])
    pred = {}
    for (v, y), T in F.d.items():
        for t in T: pred.setdefault((t, y), []).append(v)
    stack = list(B)
    while stack:
        u2, v2 = stack.pop()
        for y in F.Y:
            for u in pred.get((u2, y), []):
                for v in pred.get((v2, y), []):
                    if (u, v) not in B:
                        B.add((u, v)); stack.append((u, v))
    return B

def cell_incompat(F, order, tr):
    """exact incompatibility of reachable cells from Det(F) semantics only (no Bad):
    S,T incompatible iff some x has post_x S, post_x T nonempty with different outputs."""
    m = len(order)
    out = [F.col[next(iter(S))] for S in order]
    inc = set((i, j) for i in range(m) for j in range(m) if out[i] != out[j])
    pred = {}
    for (i, y), j in tr.items(): pred.setdefault((j, y), []).append(i)
    stack = list(inc)
    while stack:
        a, b = stack.pop()
        for y in F.Y:
            for i in pred.get((a, y), []):
                for j in pred.get((b, y), []):
                    if (i, j) not in inc: inc.add((i, j)); stack.append((i, j))
    return inc

class Pool:
    def __init__(s): s.top = 0
    def new(s): s.top += 1; return s.top

def exactly_one(lits, pool, cl):
    cl.append(list(lits))
    enc = CardEnc.atmost(lits=list(lits), bound=1, top_id=pool.top, encoding=EncType.seqcounter)
    pool.top = max(pool.top, enc.nv); cl.extend(enc.clauses)

def dfa_sat(F, k, order, tr):
    """Is there a complete DFA with k states output-simulating SSO F?  Det(F) semantics:
    r[q][S] = 'some string with cell S reaches q'.  Independent of Bad/cells theorem."""
    m = len(order); P = Pool(); cl = []
    out = [F.col[next(iter(S))] for S in order]
    colours = sorted(set(F.col))
    dv = {(q, y, p): P.new() for q in range(k) for y in F.Y for p in range(k)}
    ov = {(q, c): P.new() for q in range(k) for c in colours}
    r = {(q, i): P.new() for q in range(k) for i in range(m)}
    for q in range(k):
        for y in F.Y: exactly_one([dv[q, y, p] for p in range(k)], P, cl)
        exactly_one([ov[q, c] for c in colours], P, cl)
    cl.append([r[0, 0]])
    for q in range(k):
        for i in range(m):
            cl.append([-r[q, i], ov[q, out[i]]])
            for y in F.Y:
                if (i, y) in tr:
                    j = tr[(i, y)]
                    for p in range(k): cl.append([-r[q, i], -dv[q, y, p], r[p, j]])
    # symmetry breaking light: none (correctness first)
    with Solver(bootstrap_with=cl) as s: return s.solve()

def cover_sat(F, k, B, reach, restrict=None):
    """cells formulation: k subsets U_j of reachable vertices, Bad-independent, V0 in U_0,
    closed.  restrict='mis' forces every U_j to be a maximal independent set of Bad|reach."""
    P = Pool(); cl = []
    R = sorted(reach)
    u = {(j, v): P.new() for j in range(k) for v in R}
    t = {(j, y, p): P.new() for j in range(k) for y in F.Y for p in range(k)}
    for v in F.V0: cl.append([u[0, v]])
    for j in range(k):
        for a in R:
            for b in R:
                if a < b and ((a, b) in B or (b, a) in B): cl.append([-u[j, a], -u[j, b]])
            if (a, a) in B: cl.append([-u[j, a]])
        for y in F.Y:
            exactly_one([t[j, y, p] for p in range(k)], P, cl)
            for a in R:
                for b in F.d.get((a, y), ()):
                    if b in reach:
                        for p in range(k): cl.append([-u[j, a], -t[j, y, p], u[p, b]])
        if restrict == 'mis':
            for a in R:
                cl.append([u[j, a]] + [u[j, b] for b in R if b != a and ((a, b) in B or (b, a) in B)])
    with Solver(bootstrap_with=cl) as s: return s.solve()

def quotient_sat(F, k, order, tr, inc):
    """partition of reachable cells into k classes, pairwise compatible, deterministic."""
    m = len(order); P = Pool(); cl = []
    x = {(i, j): P.new() for i in range(m) for j in range(k)}
    t = {(j, y, p): P.new() for j in range(k) for y in F.Y for p in range(k)}
    for i in range(m): exactly_one([x[i, j] for j in range(k)], P, cl)
    cl.append([x[0, 0]])
    for (a, b) in inc:
        if a < b:
            for j in range(k): cl.append([-x[a, j], -x[b, j]])
    for j in range(k):
        for y in F.Y: exactly_one([t[j, y, p] for p in range(k)], P, cl)
    for (i, y), i2 in tr.items():
        for j in range(k):
            for p in range(k): cl.append([-x[i, j], -t[j, y, p], x[i2, p]])
    with Solver(bootstrap_with=cl) as s: return s.solve()

def chrom_sat(m, inc, k):
    P = Pool(); cl = []
    x = {(i, j): P.new() for i in range(m) for j in range(k)}
    for i in range(m): cl.append([x[i, j] for j in range(k)])
    for (a, b) in inc:
        if a < b:
            for j in range(k): cl.append([-x[a, j], -x[b, j]])
    with Solver(bootstrap_with=cl) as s: return s.solve()

def minimize(pred, lo=1, hi=None):
    k = lo
    while not pred(k): k += 1
    return k

def clique_number(m, inc):
    # small exact max clique by simple branch and bound
    adj = [set() for _ in range(m)]
    for a, b in inc:
        if a != b: adj[a].add(b); adj[b].add(a)
    best = [0]
    def bb(R, P):
        if not P:
            best[0] = max(best[0], R); return
        if R + len(P) <= best[0]: return
        for v in list(P):
            bb(R + 1, P & adj[v]); P = P - {v}
            if R + len(P) <= best[0]: return
    bb(0, set(range(m)))
    return best[0]

def reachable_vertices(order):
    s = set()
    for S in order: s |= S
    return s
