"""Refuter-2 independent code. Filter = (cols: dict v->colour, tr: dict (v,y)->frozenset, V0 set)."""
import itertools
from collections import defaultdict, deque
from pysat.solvers import Glucose4

class Fil:
    def __init__(s):
        s.col = {}; s.tr = defaultdict(set); s.V0 = set()
    def v(s, x, c):
        assert s.col.get(x, c) == c; s.col[x] = c
    def e(s, a, y, b):
        assert a in s.col and b in s.col, (a, y, b); s.tr[(a, y)].add(b)
    def Y(s):
        if hasattr(s, "_Y"): return s._Y
        return sorted({y for (_, y) in s.tr}, key=str)
    def post(s, S, y):
        o = set()
        for x in S: o |= s.tr.get((x, y), set())
        return frozenset(o)
    def run(s, w):
        S = frozenset(s.V0)
        for y in w: S = s.post(S, y)
        return S
    def infos(s):
        st = frozenset(s.V0); seen = {st}; dq = deque([st]); Y = s.Y()
        while dq:
            S = dq.popleft()
            for y in Y:
                P = s.post(S, y)
                if P and P not in seen: seen.add(P); dq.append(P)
        return seen
    def sso(s):
        return all(len({s.col[x] for x in S}) == 1 for S in s.infos())

def conflict(F, A, B):
    Y = F.Y(); st = (frozenset(A), frozenset(B)); seen = {st}; dq = deque([st])
    while dq:
        a, b = dq.popleft()
        if {F.col[x] for x in a} | {F.col[x] for x in b} and len({F.col[x] for x in a | b}) > 1:
            return True
        for y in Y:
            a2, b2 = F.post(a, y), F.post(b, y)
            if a2 and b2 and (a2, b2) not in seen: seen.add((a2, b2)); dq.append((a2, b2))
    return False

def check_dfa_simulates(F, delta, q0, out):
    """delta: dict (q,y)->q ; out: q->colour. Union semantics, SSO-agnostic check
    by exploring (infostate, q) pairs."""
    Y = F.Y(); st = (frozenset(F.V0), q0); seen = {st}; dq = deque([st])
    while dq:
        S, q = dq.popleft()
        cs = {F.col[x] for x in S}
        if out[q] not in cs: return False, ('colour', S, q)
        for y in Y:
            P = F.post(S, y)
            if not P: continue
            if (q, y) not in delta: return False, ('undef', S, q, y)
            n = (P, delta[(q, y)])
            if n not in seen: seen.add(n); dq.append(n)
    return True, len(seen)

def sat_sim(F, k, fix=None):
    """Exists DFA <=k states simulating SSO F? product-pair encoding, own implementation.
    fix: list of strings that are pairwise conflicting -> forced to state i."""
    V = list(F.col); Y = F.Y(); C = sorted(set(F.col.values()), key=str)
    n = [0]
    def nv(): n[0] += 1; return n[0]
    X = {(v, q): nv() for v in V for q in range(k)}
    D = {(q, y, p): nv() for q in range(k) for y in Y for p in range(k)}
    O = {(q, c): nv() for q in range(k) for c in C}
    S = Glucose4()
    for q in range(k):
        for y in Y:
            for p1 in range(k):
                for p2 in range(p1 + 1, k): S.add_clause([-D[q, y, p1], -D[q, y, p2]])
        for c1, c2 in itertools.combinations(C, 2): S.add_clause([-O[q, c1], -O[q, c2]])
    for v in F.V0: S.add_clause([X[v, 0]])
    out = defaultdict(dict)
    for (v, y), ws in F.tr.items(): out[v][y] = ws
    for v in V:
        for q in range(k):
            S.add_clause([-X[v, q], O[q, F.col[v]]])
            for y, ws in out[v].items():
                S.add_clause([-X[v, q]] + [D[q, y, p] for p in range(k)])
                for p in range(k):
                    for w in ws: S.add_clause([-X[v, q], -D[q, y, p], X[w, p]])
    if fix:
        pre = {}
        def R(w):
            if w not in pre: pre[w] = [nv() for _ in range(k)]
            return pre[w]
        R(())
        S.add_clause([R(())[0]])
        for w in fix:
            for j in range(1, len(w) + 1):
                a, b = R(w[:j - 1]), R(w[:j])
                y = w[j - 1]
                for q in range(k):
                    for p in range(k):
                        S.add_clause([-a[q], -D[q, y, p], b[p]])
                        S.add_clause([-a[q], -b[p], D[q, y, p]])
        for w, vars_ in pre.items():
            S.add_clause(vars_)  # at least one (run defined)
            for p1 in range(k):
                for p2 in range(p1 + 1, k): S.add_clause([-vars_[p1], -vars_[p2]])
        for i, w in enumerate(fix): S.add_clause([R(tuple(w))[i]])
    r = S.solve(); S.delete(); return r

def min_exact(F, lo=1, hi=60):
    for k in range(lo, hi + 1):
        if sat_sim(F, k): return k
    return None
