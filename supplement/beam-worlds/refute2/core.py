"""Independent from-scratch code (refuter #2, track robot).

Filter: dict with keys
  V: list of vertices, V0: set, Y: list of letters, delta: dict (v,y)->set(v'), col: dict v->frozenset, C: frozenset
Exact min simulator size via SAT over the reachable information-state graph.
"""
import itertools, random
from pysat.solvers import Glucose4


def info_graph(F, absorbing=None, cap=200000):
    """Reachable nonempty information states.  If absorbing(I) is True the state is
    unconstrained forever (we drop it: it imposes no constraint)."""
    I0 = frozenset(F['V0'])
    states = {I0: 0}
    order = [I0]
    edges = []  # (i, y, j)
    k = 0
    while k < len(order):
        I = order[k]; k += 1
        if absorbing is not None and absorbing(I):
            continue
        for y in F['Y']:
            J = set()
            for v in I:
                J |= F['delta'].get((v, y), set())
            if not J:
                continue
            J = frozenset(J)
            if J not in states:
                states[J] = len(order); order.append(J)
                if len(order) > cap:
                    raise RuntimeError('cap')
            edges.append((states[I], y, states[J]))
    return order, edges


def colours(F, I):
    s = set()
    for v in I:
        s |= F['col'][v]
    return frozenset(s)


def sat_sim(F, k, absorbing=None, graph=None):
    """Is there a complete deterministic F' with k states output-simulating F?"""
    order, edges = graph if graph is not None else info_graph(F, absorbing)
    Cs = sorted(F['C'], key=str)
    Y = F['Y']
    cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    t = {(q, y, p): new() for q in range(k) for y in Y for p in range(k)}
    o = {(q, c): new() for q in range(k) for c in Cs}
    r = {}
    live = set([0])
    for (i, y, j) in edges:
        live.add(i); live.add(j)
    absorbed = set()
    if absorbing is not None:
        absorbed = {i for i, I in enumerate(order) if absorbing(I)}
    for i in live:
        for q in range(k):
            r[(i, q)] = new()
    S = Glucose4()
    for q in range(k):
        for y in Y:
            S.add_clause([t[(q, y, p)] for p in range(k)])
            for p1 in range(k):
                for p2 in range(p1 + 1, k):
                    S.add_clause([-t[(q, y, p1)], -t[(q, y, p2)]])
        S.add_clause([o[(q, c)] for c in Cs])
    S.add_clause([r[(0, 0)]])
    for i in live:
        if i in absorbed:
            continue
        allowed = colours(F, order[i])
        for q in range(k):
            # r -> some chosen colour of q in allowed: q has exactly-one? we allow sets of colours,
            # require: if r[i,q] then q's (single) output in allowed.  Enforce single output:
            for c in Cs:
                if c not in allowed:
                    S.add_clause([-r[(i, q)], -o[(q, c)]])
    for q in range(k):
        for c1 in range(len(Cs)):
            for c2 in range(c1 + 1, len(Cs)):
                S.add_clause([-o[(q, Cs[c1])], -o[(q, Cs[c2])]])
    for (i, y, j) in edges:
        if i in absorbed:
            continue
        for q in range(k):
            for p in range(k):
                S.add_clause([-r[(i, q)], -t[(q, y, p)], r[(j, p)]])
    res = S.solve()
    S.delete()
    return res


def min_sim(F, absorbing=None, kmax=12, lo=1):
    g = info_graph(F, absorbing)
    for k in range(lo, kmax + 1):
        if sat_sim(F, k, absorbing, g):
            return k
    return None


def brute_min(F, kmax=3):
    """Enumerate all complete DFAs with <=kmax states; check simulation by product BFS."""
    Y = F['Y']; Cs = sorted(F['C'], key=str)
    for k in range(1, kmax + 1):
        qs = range(k)
        keys = [(q, y) for q in qs for y in Y]
        for tr in itertools.product(qs, repeat=len(keys)):
            T = dict(zip(keys, tr))
            for out in itertools.product(Cs, repeat=k):
                if check_sim(F, T, out):
                    return k
    return None


def check_sim(F, T, out):
    I0 = frozenset(F['V0'])
    seen = {(I0, 0)}
    stack = [(I0, 0)]
    while stack:
        I, q = stack.pop()
        if out[q] not in colours(F, I):
            return False
        for y in F['Y']:
            J = set()
            for v in I:
                J |= F['delta'].get((v, y), set())
            if not J:
                continue
            st = (frozenset(J), T[(q, y)])
            if st not in seen:
                seen.add(st); stack.append(st)
    return True


def rand_filter(rng, n=None, ny=None, nc=None, p=None, single=False, nv0=None):
    n = n or rng.randint(2, 4)
    ny = ny or rng.randint(1, 2)
    nc = nc or rng.randint(2, 3)
    p = p if p is not None else rng.choice([0.2, 0.3, 0.45])
    V = list(range(n)); Y = ['y%d' % i for i in range(ny)]; C = frozenset('c%d' % i for i in range(nc))
    Cl = sorted(C)
    delta = {}
    for v in V:
        for y in Y:
            for w in V:
                if rng.random() < p:
                    delta.setdefault((v, y), set()).add(w)
    col = {}
    for v in V:
        if single:
            col[v] = frozenset([rng.choice(Cl)])
        else:
            k = rng.choice([1, 1, 1, 2, nc])
            col[v] = frozenset(rng.sample(Cl, k))
    nv0 = nv0 or rng.choice([1, 1, 2])
    V0 = set(rng.sample(V, min(nv0, n)))
    return dict(V=V, V0=V0, Y=Y, delta=delta, col=col, C=C)
