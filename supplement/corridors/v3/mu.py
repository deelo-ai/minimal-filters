# Exact minimum simulator size via down-closed, letter-closed families of compatible blocks.
# From scratch (session 3).  Filter: n vertices, letters = list of relations (list of lists of successors),
# V0 bitmask, colours: list of colour-bitmasks per vertex.
import sys, time, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def post(rel, S):
    r = 0
    i = 0
    while S:
        if S & 1:
            for t in rel[i]: r |= 1 << t
        S >>= 1; i += 1
    return r

def reach(n, letters, V0):
    seen = {V0}; st = [V0]
    while st:
        S = st.pop()
        for L in letters:
            T = post(L, S)
            if T and T not in seen: seen.add(T); st.append(T)
    return sorted(seen, key=lambda S: (-bin(S).count('1'), S))

def colset(cols, S):
    c = 0; i = 0
    while S:
        if S & 1: c |= cols[i]
        S >>= 1; i += 1
    return c

def incompat(n, letters, cols, R):
    idx = {S: i for i, S in enumerate(R)}
    m = len(R)
    bad = set()
    # backward BFS on pairs
    pre = {}
    for L in letters:
        for S in R:
            pre.setdefault((id(L), post(L, S)), []).append(S)
    queue = []
    for i in range(m):
        for j in range(i + 1, m):
            if colset(cols, R[i]) & colset(cols, R[j]) == 0:
                bad.add((R[i], R[j])); bad.add((R[j], R[i])); queue.append((R[i], R[j]))
    while queue:
        A, B = queue.pop()
        for L in letters:
            for S in pre.get((id(L), A), []):
                for T in pre.get((id(L), B), []):
                    if S != T and (S, T) not in bad:
                        bad.add((S, T)); bad.add((T, S)); queue.append((S, T))
    return bad

def candidates(n, cols, R, bad):
    allc = 0
    for c in cols: allc |= c
    fams = []
    def ext(cur, cc, j0):
        for j in range(j0, len(R)):
            S = R[j]; c2 = cc & colset(cols, S)
            if c2 and all((S, T) not in bad for T in cur):
                nf = cur + [S]; fams.append(frozenset(nf)); ext(nf, c2, j + 1)
    ext([], allc, 0)
    return fams

def build(n, letters, V0, cols):
    R = reach(n, letters, V0)
    bad = incompat(n, letters, cols, R)
    fams = candidates(n, cols, R, bad)
    return R, bad, fams

def solve(n, letters, V0, cols, k, data=None, solver='cadical153', want_model=False):
    R, bad, fams = data if data else build(n, letters, V0, cols)
    fs = set(fams)
    N = len(fams)
    X = {K: i + 1 for i, K in enumerate(fams)}
    Mx = {K: N + i + 1 for i, K in enumerate(fams)}
    cl = [[X[frozenset([V0])]]]
    for K in fams:
        if len(K) > 1:
            for S in K: cl.append([-X[K], X[K - {S}]])
        for L in letters:
            img = frozenset(x for x in (post(L, S) for S in K) if x)
            if img and img != K:
                if img in fs: cl.append([-X[K], X[img]])
                else: cl.append([-X[K]])
        ext_ = [X[K | {S}] for S in R if S not in K and (K | {S}) in fs]
        cl.append([-X[K], Mx[K]] + ext_)
    card = CardEnc.atmost([Mx[K] for K in fams], bound=k, top_id=2 * N, encoding=EncType.seqcounter)
    with Solver(name=solver, bootstrap_with=cl + card.clauses) as s:
        r = s.solve()
        if r and want_model:
            mod = set(v for v in s.get_model() if v > 0)
            G = [K for K in fams if X[K] in mod]
            Gs = set(G)
            mx = [K for K in G if not any((K | {S}) in Gs for S in R if S not in K)]
            return True, mx
        return r, None

def minimum(n, letters, V0, cols, lo=1, hi=None, verbose=False):
    data = build(n, letters, V0, cols)
    R = data[0]
    if hi is None: hi = len(R)
    # hi is feasible (subset construction)
    while lo < hi:
        mid = (lo + hi) // 2
        r, _ = solve(n, letters, V0, cols, mid, data)
        if verbose: print('  k=%d %s' % (mid, 'SAT' if r else 'UNSAT'), flush=True)
        if r: hi = mid
        else: lo = mid + 1
    return lo, len(R), len(data[2])

def pinj(maps):
    # maps: list of lists, entry -1 = undefined
    return [[t] if t >= 0 else [] for t in maps]
