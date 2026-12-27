"""From-scratch exact tools for state-complexity experiments on combinatorial filters.

A filter: n vertices 0..n-1, alphabet 0..m-1, trans[y][v] = bitmask of y-successors of v,
init = bitmask of initial vertices, col[v] = bitmask of colours of v (nonempty).
Union semantics: C(S) = OR of col[v] for v in S.
"""
from collections import deque
from pysat.solvers import Solver


def post(trans_y, S):
    r = 0
    v = 0
    while S:
        if S & 1:
            r |= trans_y[v]
        S >>= 1
        v += 1
    return r


def colours(col, S):
    r = 0
    v = 0
    while S:
        if S & 1:
            r |= col[v]
        S >>= 1
        v += 1
    return r


def reach(trans, init):
    """Subset construction. Returns list of info states (masks) and transition dict."""
    m = len(trans)
    idx = {init: 0}
    states = [init]
    edges = []  # (i, y, j)
    dq = deque([init])
    while dq:
        S = dq.popleft()
        i = idx[S]
        for y in range(m):
            T = post(trans[y], S)
            if T:
                if T not in idx:
                    idx[T] = len(states)
                    states.append(T)
                    dq.append(T)
                edges.append((i, y, idx[T]))
    return states, edges


def decide(trans, init, col, k, ncol=None, states=None, edges=None, budget=None):
    """Is there a deterministic simulator with <= k states? Returns (bool, model)."""
    if states is None:
        states, edges = reach(trans, init)
    m = len(trans)
    C = [colours(col, S) for S in states]
    if ncol is None:
        ncol = max(c.bit_length() for c in col)
    N = len(states)
    cnt = [0]

    def nv():
        cnt[0] += 1
        return cnt[0]
    r = [[nv() for q in range(k)] for i in range(N)]
    t = [[[nv() for q2 in range(k)] for y in range(m)] for q in range(k)]
    o = [[nv() for c in range(ncol)] for q in range(k)]
    cl = []
    cl.append([r[0][0]])
    for q in range(k):
        for y in range(m):
            cl.append([t[q][y][q2] for q2 in range(k)])
        cl.append([o[q][c] for c in range(ncol)])
    for (i, y, j) in edges:
        for q in range(k):
            for q2 in range(k):
                cl.append([-r[i][q], -t[q][y][q2], r[j][q2]])
    for i in range(N):
        for q in range(k):
            for c in range(ncol):
                if not (C[i] >> c) & 1:
                    cl.append([-r[i][q], -o[q][c]])
    with Solver(name='g4', bootstrap_with=cl) as s:
        if budget is None:
            ok = s.solve()
        else:
            s.conf_budget(budget)
            ok = s.solve_limited()
            if ok is None:
                return None, None
        if not ok:
            return False, None
        mod = set(l for l in s.get_model() if l > 0)
        delta = [[next(q2 for q2 in range(k) if t[q][y][q2] in mod) for y in range(m)] for q in range(k)]
        out = [next(c for c in range(ncol) if o[q][c] in mod) for q in range(k)]
        return True, (delta, out)


def check_sim(trans, init, col, delta, out):
    """Independent check: product BFS of Det(F) with deterministic (delta,out), state 0 initial."""
    m = len(trans)
    seen = set()
    dq = deque([(init, 0)])
    seen.add((init, 0))
    while dq:
        S, q = dq.popleft()
        if not (colours(col, S) >> out[q]) & 1:
            return False
        for y in range(m):
            T = post(trans[y], S)
            if T:
                p = (T, delta[q][y])
                if p not in seen:
                    seen.add(p)
                    dq.append(p)
    return True


def min_det(trans, init, col, lo=1, hi=None):
    states, edges = reach(trans, init)
    if hi is None:
        hi = len(states)
    ncol = max(c.bit_length() for c in col)
    best = hi
    # ascending search from lo
    k = lo
    while k < best:
        ok, mdl = decide(trans, init, col, k, ncol, states, edges)
        if ok:
            assert check_sim(trans, init, col, *mdl)
            return k
        k += 1
    return best
