"""Generic union-semantics filter tools (written from scratch for track 'reversible').

A filter: n vertices, V0 (iterable), colours col[v] (frozenset), letters: list of names,
delta[z] : dict v -> v (partial function).  Union semantics:
  I(w) = set of vertices reachable from V0 on w,  C(w) = union of col over I(w),
  a simulator is a complete DFA D with an output colour per state s.t. for all w with
  I(w) != {} : out(D(w)) in C(w).
"""
import itertools
from pysat.solvers import Solver


def info_automaton(V0, delta, letters):
    """BFS over information states. Returns (states list, index dict, trans dict (i,z)->j)."""
    start = frozenset(V0)
    states = [start]
    idx = {start: 0}
    trans = {}
    k = 0
    while k < len(states):
        S = states[k]
        for z in letters:
            d = delta[z]
            T = frozenset(d[v] for v in S if v in d)
            if not T:
                continue
            if T not in idx:
                idx[T] = len(states)
                states.append(T)
            trans[(k, z)] = idx[T]
        k += 1
    return states, idx, trans


def colours_of(S, col):
    out = set()
    for v in S:
        out |= col[v]
    return frozenset(out)


def is_reversible(delta, inv):
    """delta[z] partial injective and delta[inv[z]] = delta[z]^{-1}."""
    for z, d in delta.items():
        if len(set(d.values())) != len(d):
            return False
        di = delta[inv[z]]
        for u, v in d.items():
            if di.get(v) != u:
                return False
    return True


def check_simulator(D, Dout, q0, V0, delta, letters, col, maxpairs=10**7):
    """Exact check: BFS on reachable pairs (D-state, info state). Returns (ok, npairs, witness)."""
    start = (q0, frozenset(V0))
    seen = {start}
    stack = [start]
    while stack:
        q, S = stack.pop()
        if Dout[q] not in colours_of(S, col):
            return False, len(seen), (q, S)
        for z in letters:
            d = delta[z]
            T = frozenset(d[v] for v in S if v in d)
            if not T:
                continue
            p = (D[q][z], T)
            if p not in seen:
                seen.add(p)
                if len(seen) > maxpairs:
                    raise RuntimeError('too many pairs')
                stack.append(p)
    return True, len(seen), None


def sat_le_k(states, trans, letters, Cset, k, solver='cd15', clique=None, assumptions_time=None):
    """Is there a k-state simulator of the information automaton?  Cset[i] = admissible colours.
    clique: optional list of info-state indices that are pairwise 'incompatible' is NOT used (kept simple)."""
    N = len(states)
    allc = sorted(set().union(*Cset), key=str)
    vid = itertools.count(1)
    r = [[next(vid) for _ in range(k)] for _ in range(N)]
    t = {(q, z, p): next(vid) for q in range(k) for z in letters for p in range(k)}
    o = {(q, c): next(vid) for q in range(k) for c in allc}
    cl = []
    # D-state 0 is initial
    cl.append([r[0][0]])
    for q in range(k):
        for z in letters:
            cl.append([t[(q, z, p)] for p in range(k)])
            for p1 in range(k):
                for p2 in range(p1 + 1, k):
                    cl.append([-t[(q, z, p1)], -t[(q, z, p2)]])
        cl.append([o[(q, c)] for c in allc])
        for c1 in range(len(allc)):
            for c2 in range(c1 + 1, len(allc)):
                cl.append([-o[(q, allc[c1])], -o[(q, allc[c2])]])
    for i in range(N):
        for q in range(k):
            for c in allc:
                if c not in Cset[i]:
                    cl.append([-r[i][q], -o[(q, c)]])
    for (i, z), j in trans.items():
        for q in range(k):
            for p in range(k):
                cl.append([-r[i][q], -t[(q, z, p)], r[j][p]])
    # light symmetry breaking: transitions out of state q target states <= max_used+1 (BFS-ish)
    with Solver(name=solver, bootstrap_with=cl) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    if not ok:
        return False, None
    m = set(x for x in model if x > 0)
    D = [{z: next(p for p in range(k) if t[(q, z, p)] in m) for z in letters} for q in range(k)]
    out = [next(c for c in allc if o[(q, c)] in m) for q in range(k)]
    return True, (D, out)


def sat_min(V0, delta, letters, col, kmax=64, solver='cd15'):
    states, idx, trans = info_automaton(V0, delta, letters)
    Cset = [colours_of(S, col) for S in states]
    for k in range(1, kmax + 1):
        ok, sol = sat_le_k(states, trans, letters, Cset, k, solver)
        if ok:
            return k, sol, len(states)
    return None, None, len(states)
