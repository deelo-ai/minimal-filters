"""Generic tools for single-colour-per-vertex filters (own code, written from scratch).
A filter: dict with keys V0 (list), col (dict v->colour), tr (dict v -> dict y -> set(w)), Y (list)."""
from collections import defaultdict, deque
import itertools

def mk():
    return {'V0': [], 'col': {}, 'tr': defaultdict(lambda: defaultdict(set)), 'Y': set()}

def add_v(F, v, c):
    assert v not in F['col'] or F['col'][v] == c, (v, c, F['col'].get(v))
    F['col'][v] = c

def add_e(F, v, y, w):
    assert v in F['col'] and w in F['col'], (v, y, w)
    F['tr'][v][y].add(w); F['Y'].add(y)

def post(F, S, y):
    out = set()
    for v in S:
        d = F['tr'].get(v)
        if d is not None and y in d:
            out |= d[y]
    return frozenset(out)

def syms_of(F, S):
    ys = set()
    for v in S:
        d = F['tr'].get(v)
        if d:
            ys |= {y for y in d if d[y]}
    return ys

def reached(F):
    """All non-empty reached sets and the transition graph between them (subset construction)."""
    s0 = frozenset(F['V0'])
    seen = {s0: ()}  # set -> a witness string (tuple)
    dq = deque([s0]); edges = {}
    while dq:
        S = dq.popleft()
        for y in syms_of(F, S):
            T = post(F, S, y)
            if T:
                edges[(S, y)] = T
                if T not in seen:
                    seen[T] = seen[S] + (y,); dq.append(T)
    return seen, edges

def is_sso(F, sets):
    return all(len({F['col'][v] for v in S}) == 1 for S in sets)

def local_inj(F, sets):
    bad = []
    for S in sets:
        for y in syms_of(F, S):
            cnt = defaultdict(list)
            for v in S:
                for w in F['tr'][v].get(y, ()):
                    cnt[w].append(v)
            for w, l in cnt.items():
                if len(l) > 1: bad.append((S, y, w, l))
    return bad

def spine_exact(F, sets, P, exactly=True):
    return [S for S in sets if (len(S & P) != 1 if exactly else len(S & P) > 1)]

def ambiguous(F, fin):
    """Square-automaton test: is there a word with two distinct accepting runs (start V0, end in fin)?"""
    fin = set(fin)
    # forward reachable pairs
    start = [(p, q) for p in F['V0'] for q in F['V0']]
    seen = set(start); dq = deque(start); succ = defaultdict(set)
    while dq:
        p, q = dq.popleft()
        dp, dqq = F['tr'].get(p, {}), F['tr'].get(q, {})
        for y in set(dp) & set(dqq):
            for p2 in dp[y]:
                for q2 in dqq[y]:
                    succ[(p, q)].add((p2, q2))
                    if (p2, q2) not in seen:
                        seen.add((p2, q2)); dq.append((p2, q2))
    pred = defaultdict(set)
    for a, bs in succ.items():
        for b in bs: pred[b].add(a)
    co = {x for x in seen if x[0] in fin and x[1] in fin}
    dq = deque(co)
    while dq:
        x = dq.popleft()
        for a in pred[x]:
            if a not in co:
                co.add(a); dq.append(a)
    wit = [x for x in co if x[0] != x[1]]
    return (len(wit) > 0), wit[:3]

def joint_spec_equal(F, G):
    """Same language and same output on every string (both single-colour, SSO)."""
    s0 = (frozenset(F['V0']), frozenset(G['V0']))
    seen = {s0}; dq = deque([s0])
    while dq:
        A, B = dq.popleft()
        if bool(A) != bool(B): return False, (A, B)
        if A:
            ca = {F['col'][v] for v in A}; cb = {G['col'][v] for v in B}
            if ca != cb: return False, (A, B)
        for y in syms_of(F, A) | syms_of(G, B):
            n = (post(F, A, y), post(G, B, y))
            if (n[0] or n[1]) and n not in seen:
                seen.add(n); dq.append(n)
    return True, len(seen)

def bad_pairs(F):
    """Least backward-closed relation containing colour-different pairs (unordered pairs as frozensets)."""
    V = list(F['col'])
    pred = defaultdict(lambda: defaultdict(set))  # w -> y -> {v}
    for v, d in F['tr'].items():
        for y, ws in d.items():
            for w in ws: pred[w][y].add(v)
    bad = set(); dq = deque()
    bycol = defaultdict(list)
    for v in V: bycol[F['col'][v]].append(v)
    # initial: all pairs with different colours -- only add those that have predecessors pairs lazily
    cols = list(bycol)
    def isbad(u, v):
        return F['col'][u] != F['col'][v] or frozenset((u, v)) in bad
    # propagate: from every differently coloured pair or bad pair (u,v), add (pu,pv) for common symbols
    init = []
    for i, c1 in enumerate(cols):
        for c2 in cols[i+1:]:
            for u in bycol[c1]:
                if not pred[u]: continue
                for v in bycol[c2]:
                    if pred[v]: init.append((u, v))
    dq = deque(init)
    while dq:
        u, v = dq.popleft()
        for y in set(pred[u]) & set(pred[v]):
            for pu in pred[u][y]:
                for pv in pred[v][y]:
                    if pu == pv: continue
                    if F['col'][pu] != F['col'][pv]: continue
                    key = frozenset((pu, pv))
                    if key not in bad:
                        bad.add(key); dq.append((pu, pv))
    return isbad

def sets_conflict(isbad, A, B):
    return any(isbad(u, v) for u in A for v in B if u != v) 
