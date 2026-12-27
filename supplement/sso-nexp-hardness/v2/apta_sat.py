"""Exact minimum simulator of an ACYCLIC SSO filter via explicit DFA identification on the
prefix tree of L(F) (all strings), WITHOUT any fooling-set information.
Symmetry breaking: first-occurrence ordering of states along a BFS order of tree nodes
(sound for every DFA: rename states by first use). Exact for SSO input: a k-state simulator
is exactly a k-colouring of the tree nodes that is a deterministic, label-respecting map."""
import itertools
from collections import deque
from pysat.solvers import Cadical153


def apta(F):
    Y = sorted(F.Y, key=str)
    nodes = [frozenset(F.V0)]; par = [None]; lab = []
    dq = deque([0]); children = {}
    while dq:
        n = dq.popleft()
        S = nodes[n]
        cs = {F.col[v] for v in S}; assert len(cs) == 1
        while len(lab) <= n: lab.append(None)
        lab[n] = next(iter(cs))
        for y in Y:
            S2 = F.post(S, y)
            if S2:
                nodes.append(S2); par.append((n, y)); children[(n, y)] = len(nodes) - 1
                dq.append(len(nodes) - 1)
    return nodes, par, lab, Y


def min_sat(F, k, limit_nodes=200000):
    nodes, par, lab, Y = apta(F)
    N = len(nodes)
    assert N <= limit_nodes, N
    cols = sorted(set(lab))
    cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    x = [[new() for q in range(k)] for n in range(N)]
    d = {(q, y, p): new() for q in range(k) for y in Y for p in range(k)}
    z = {(q, c): new() for q in range(k) for c in cols}
    u = [[new() for q in range(k)] for n in range(N)]  # u[n][q]: some node <= n has state q
    cls = []
    for n in range(N):
        cls.append([x[n][q] for q in range(k)])
        for q1, q2 in itertools.combinations(range(k), 2):
            cls.append([-x[n][q1], -x[n][q2]])
        for q in range(k):
            cls.append([-x[n][q], z[(q, lab[n])]])
    for q in range(k):
        for c1, c2 in itertools.combinations(cols, 2):
            cls.append([-z[(q, c1)], -z[(q, c2)]])
        for y in Y:
            for p1, p2 in itertools.combinations(range(k), 2):
                cls.append([-d[(q, y, p1)], -d[(q, y, p2)]])
    for n in range(1, N):
        pn, y = par[n]
        for q in range(k):
            for p in range(k):
                cls.append([-x[pn][q], -x[n][p], d[(q, y, p)]])
    # symmetry breaking: root in state 0; node n may use state q>=1 only if q-1 used before n
    cls.append([x[0][0]])
    for n in range(N):
        for q in range(k):
            # u[n][q] <-> x[n][q] or u[n-1][q]
            prev = u[n - 1][q] if n > 0 else None
            cls.append([-x[n][q], u[n][q]])
            if prev:
                cls.append([-prev, u[n][q]])
                cls.append([-u[n][q], x[n][q], prev])
            else:
                cls.append([-u[n][q], x[n][q]])
            if q >= 1:
                if n == 0:
                    cls.append([-x[n][q]])
                else:
                    cls.append([-x[n][q], u[n - 1][q - 1]])
    s = Cadical153(bootstrap_with=cls)
    r = s.solve()
    s.delete()
    return r, N
