"""From-scratch exact tools for PFDM (union semantics, Zhang-Shell filters).

A filter is a dict:
  V   : list of vertex names
  V0  : set of initial vertices
  Y   : list of observation letters
  tr  : dict (v, y) -> set of successors
  col : dict v -> frozenset of colours (non-empty)
  C   : set of all colours
"""
import itertools
from pysat.solvers import Cadical153


def mk(V, V0, Y, tr, col):
    C = set()
    for v in V:
        C |= set(col[v])
    return dict(V=list(V), V0=set(V0), Y=list(Y), tr={k: set(s) for k, s in tr.items()},
                col={v: frozenset(col[v]) for v in V}, C=C)


def post(F, S, y):
    out = set()
    for v in S:
        out |= F['tr'].get((v, y), set())
    return frozenset(out)


def colours(F, S):
    out = set()
    for v in S:
        out |= F['col'][v]
    return frozenset(out)


def det(F, limit=10 ** 6):
    """Subset construction. Returns (states list, index of initial, succ dict (i,y)->j, cols list)."""
    S0 = frozenset(F['V0'])
    if not S0:
        return [], None, {}, []
    idx = {S0: 0}
    st = [S0]
    succ = {}
    i = 0
    while i < len(st):
        S = st[i]
        for y in F['Y']:
            T = post(F, S, y)
            if T:
                if T not in idx:
                    idx[T] = len(st)
                    st.append(T)
                    if len(st) > limit:
                        raise RuntimeError('too many info states')
                succ[(i, y)] = idx[T]
        i += 1
    cols = [colours(F, S) for S in st]
    return st, 0, succ, cols


def free_states(F, st, succ, cols):
    """Info states S such that every info state reachable from S (incl. S) admits all colours.
    Strings reaching them impose no constraint on a simulator."""
    allc = frozenset(F['C'])
    n = len(st)
    bad = [cols[i] != allc for i in range(n)]
    # propagate badness backwards: i is non-free if some reachable j is bad
    rev = {}
    for (i, y), j in succ.items():
        rev.setdefault(j, set()).add(i)
    nonfree = set(i for i in range(n) if bad[i])
    stack = list(nonfree)
    while stack:
        j = stack.pop()
        for i in rev.get(j, ()):
            if i not in nonfree:
                nonfree.add(i)
                stack.append(i)
    return set(range(n)) - nonfree


def sim_exists_sat(F, k, D=None, prune=True):
    """Is there a deterministic filter with <= k states output-simulating F?  SAT (product encoding)."""
    if D is None:
        D = det(F)
    st, i0, succ, cols = D
    if not st:
        return True
    free = free_states(F, st, succ, cols) if prune else set()
    if i0 in free:
        return True
    live = [i for i in range(len(st)) if i not in free]
    Cl = sorted(F['C'], key=str)
    letters = sorted(set(y for (i, y), j in succ.items() if i not in free and j not in free), key=str)
    cnt = [0]

    def nv():
        cnt[0] += 1
        return cnt[0]
    T = {(q, y, r): nv() for q in range(k) for y in letters for r in range(k)}
    Col = {(q, c): nv() for q in range(k) for c in Cl}
    R = {(i, q): nv() for i in live for q in range(k)}
    cl = []
    cl.append([R[(i0, 0)]])
    for q in range(k):
        for y in letters:
            cl.append([T[(q, y, r)] for r in range(k)])
            for r1 in range(k):
                for r2 in range(r1 + 1, k):
                    cl.append([-T[(q, y, r1)], -T[(q, y, r2)]])
        cl.append([Col[(q, c)] for c in Cl])
    for i in live:
        for q in range(k):
            for c in Cl:
                if c not in cols[i]:
                    cl.append([-R[(i, q)], -Col[(q, c)]])
            for y in letters:
                j = succ.get((i, y))
                if j is None or j in free:
                    continue
                for r in range(k):
                    cl.append([-R[(i, q)], -T[(q, y, r)], R[(j, r)]])
    with Cadical153(bootstrap_with=cl) as s:
        return s.solve()


def min_sat(F, kmax=None):
    D = det(F)
    st = D[0]
    if not st:
        return 1
    hi = len(st) if kmax is None else min(kmax, len(st))
    for k in range(1, hi + 1):
        if sim_exists_sat(F, k, D):
            return k
    return None  # > kmax


def check_candidate(F, Q, q0, delta, out):
    """Direct check via the product: delta dict (q,y)->q', out dict q->colour."""
    S0 = frozenset(F['V0'])
    if not S0:
        return True
    seen = {(S0, q0)}
    stack = [(S0, q0)]
    while stack:
        S, q = stack.pop()
        if out[q] not in colours(F, S):
            return False
        for y in F['Y']:
            T = post(F, S, y)
            if not T:
                continue
            if (q, y) not in delta:
                return False
            p = (T, delta[(q, y)])
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return True


def min_brute(F, kmax):
    """Enumerate all complete single-output DFAs with <= kmax states (tiny instances only)."""
    D = det(F)
    st, i0, succ, cols = D
    if not st:
        return 1
    letters = sorted(set(y for (i, y) in succ), key=str)
    Cl = sorted(F['C'], key=str)
    for k in range(1, kmax + 1):
        Q = list(range(k))
        keys = [(q, y) for q in Q for y in letters]
        for outs in itertools.product(Cl, repeat=k):
            out = dict(enumerate(outs))
            for tgt in itertools.product(Q, repeat=len(keys)):
                delta = dict(zip(keys, tgt))
                if check_candidate(F, Q, 0, delta, out):
                    return k
    return None


def sim_exists_backtrack(F, k):
    """Independent exact check (no SAT, no pruning of free states): backtracking search over
    partial deterministic simulators, extending transitions lazily along the product with Det(F).
    Each state q keeps the set of admissible colours = intersection over info states met at q."""
    S0 = frozenset(F['V0'])
    if not S0:
        return True
    import sys
    sys.setrecursionlimit(100000)
    Y = F['Y']

    def rec(delta, adm, pairs, frontier, used):
        # frontier: list of pairs (S,q) not yet expanded
        while frontier:
            S, q = frontier.pop()
            for y in Y:
                T = post(F, S, y)
                if not T:
                    continue
                if (q, y) in delta:
                    p = (T, delta[(q, y)])
                    if p in pairs:
                        continue
                    a = adm[p[1]] & colours(F, T)
                    if not a:
                        return False
                    adm2 = dict(adm); adm2[p[1]] = a
                    return rec(delta, adm2, pairs | {p}, frontier + [(S, q), p], used)
                # branch on target of (q,y)
                for r in range(min(used + 1, k)):
                    if r < used:
                        a = adm[r] & colours(F, T)
                    else:
                        a = colours(F, T)
                    if not a:
                        continue
                    d2 = dict(delta); d2[(q, y)] = r
                    adm2 = dict(adm); adm2[r] = a
                    p = (T, r)
                    if rec(d2, adm2, pairs | {p}, frontier + [(S, q), p], max(used, r + 1)):
                        return True
                return False
        return True

    a0 = colours(F, S0)
    return rec({}, {0: a0}, frozenset({(S0, 0)}), [(S0, 0)], 1)


def min_backtrack(F, kmax):
    for k in range(1, kmax + 1):
        if sim_exists_backtrack(F, k):
            return k
    return None
