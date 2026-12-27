"""Independent generic minimiser: nondeterministic filter given as transitions (u, y, w), initial
set V0 = all states, colours col[v] (set). Union task 'U' / exact-status 'L'. Own code."""
import itertools
from pysat.solvers import Cadical153

def det(states, trans):
    by = {}
    for u, y, w in trans: by.setdefault((u, y), set()).add(w)
    Ys = sorted({y for _, y, _ in trans})
    B0 = frozenset(states); seen = {B0: 0}; order = [B0]; post = {}
    i = 0
    while i < len(order):
        B = order[i]; i += 1
        for y in Ys:
            N = set()
            for u in B: N |= by.get((u, y), set())
            if not N: continue
            N = frozenset(N)
            if N not in seen: seen[N] = len(order); order.append(N)
            post[(B, y)] = N
    return B0, order, post, Ys

def feasible(k, B0, Bs, post, Ys, allowed, outs):
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    R = {(B, q): nv() for B in Bs for q in range(k)}
    T = {(q, y, p): nv() for q in range(k) for y in Ys for p in range(k)}
    O = {(q, o): nv() for q in range(k) for o in outs}
    s = Cadical153()
    def eo(l):
        s.add_clause(l)
        for a, b in itertools.combinations(l, 2): s.add_clause([-a, -b])
    for q in range(k):
        for y in Ys: eo([T[q, y, p] for p in range(k)])
        eo([O[q, o] for o in outs])
    sing = sorted([B for B in Bs if len(B) == 1], key=lambda B: sorted(map(str, B)))
    # pin pairwise-incompatible singletons (distinct required outputs) to distinct states, sound WLOG
    reps = {}
    for B in sing:
        key = frozenset(allowed(B))
        if len(key) == 1 and all(not (key & k2) for k2 in reps): reps[key] = B
    if len(reps) > k: s.delete(); return False
    for j, B in enumerate(reps.values()): s.add_clause([R[B, j]])
    s.add_clause([R[B0, q] for q in range(k)])
    for (B, y), N in post.items():
        for q in range(k):
            for p in range(k): s.add_clause([-R[B, q], -T[q, y, p], R[N, p]])
    for B in Bs:
        al = allowed(B)
        for q in range(k):
            for o in outs:
                if o not in al: s.add_clause([-R[B, q], -O[q, o]])
    r = s.solve(); s.delete(); return r

def check_value(states, trans, col, task, claimed):
    B0, Bs, post, Ys = det(states, trans)
    if task == 'U':
        outs = sorted({c for v in states for c in col[v]})
        allowed = lambda B: set().union(*(col[v] for v in B))
    else:
        outs = sorted({c for v in states for c in col[v]}) + ['?']
        allowed = lambda B: {next(iter(col[next(iter(B))]))} if len(B) == 1 else {'?'}
    a = feasible(claimed, B0, Bs, post, Ys, allowed, outs)
    b = feasible(claimed - 1, B0, Bs, post, Ys, allowed, outs) if claimed > 1 else False
    return len(Bs), a, b
