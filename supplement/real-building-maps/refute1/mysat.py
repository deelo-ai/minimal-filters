"""Independent SAT minimiser for id-beam filters (own code, no reuse).
Graph: n rooms, doors = list of (a,b) (a==b allowed = loop door). Unknown start.
task 'U': output room in belief; task 'L': output room if singleton else '?' (exact on L(F))."""
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def tracker(n, doors):
    R = frozenset(range(n))
    def post(B, d):
        a, b = doors[d]
        out = set()
        for x in B:
            if x == a: out.add(b)
            if x == b: out.add(a)
        return frozenset(out)
    seen = {R: 0}; order = [R]; delta = {}
    i = 0
    while i < len(order):
        B = order[i]; i += 1
        for d in range(len(doors)):
            C = post(B, d)
            if not C: continue
            if C not in seen:
                seen[C] = len(order); order.append(C)
            delta[(seen[B], d)] = seen[C]
    return order, delta

def feasible(n, doors, task, k, order, delta):
    nb = len(order); D = len(doors)
    labels = list(range(n)) + (['?'] if task == 'L' else [])
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    T = {(q, d, p): nv() for q in range(k) for d in range(D) for p in range(k)}
    O = {(q, l): nv() for q in range(k) for l in range(len(labels))}
    X = {(q, b): nv() for q in range(k) for b in range(nb)}
    cl = []
    for q in range(k):
        for d in range(D):
            cl.append([T[q, d, p] for p in range(k)])
            for p1, p2 in itertools.combinations(range(k), 2):
                cl.append([-T[q, d, p1], -T[q, d, p2]])
        cl.append([O[q, l] for l in range(len(labels))])
        for l1, l2 in itertools.combinations(range(len(labels)), 2):
            cl.append([-O[q, l1], -O[q, l2]])
    # initial state is a variable I[q]; singleton witnesses pinned to states 0..|sing|-1 (sound:
    # distinct singleton beliefs are pairwise incompatible, so any solution has an injective choice)
    I = {q: nv() for q in range(k)}
    cl.append([I[q] for q in range(k)])
    for q in range(k): cl.append([-I[q], X[q, 0]])
    sing0 = [b for b in range(nb) if len(order[b]) == 1]
    if len(sing0) > k: return False
    for i, b in enumerate(sing0): cl.append([X[i, b]])
    for q in range(k):
        for b in range(nb):
            B = order[b]
            if task == 'U':
                cl.append([-X[q, b]] + [O[q, r] for r in B])
            else:
                lab = next(iter(B)) if len(B) == 1 else n
                cl.append([-X[q, b], O[q, lab]])
            for d in range(D):
                if (b, d) in delta:
                    c = delta[(b, d)]
                    for p in range(k):
                        cl.append([-X[q, b], -T[q, d, p], X[p, c]])
    # sound symmetry breaking: singleton beliefs are pairwise incompatible (disjoint colours)
    sing = [b for b in range(nb) if len(order[b]) == 1]
    # initial belief sits at state 0; put singletons at states 1.. if R incompatible? not known -> just put singletons on distinct states >=0 in order
    # generic: distinct singletons cannot share a state (disjoint required outputs)
    for i, b in enumerate(sing[:k]):
        pass
    # (implied by exactly-one outputs; kept as redundant clauses)
    for b1, b2 in itertools.combinations(sing, 2):
        for q in range(k):
            cl.append([-X[q, b1], -X[q, b2]])
    # sound symmetry breaking: first singleton (in BFS order) placed at state 1 if k>1 is NOT generally sound; omitted
    s = Cadical153(bootstrap_with=cl)
    r = s.solve(); s.delete(); return r

def minimum(n, doors, task, lo=1, hi=None):
    order, delta = tracker(n, doors)
    if hi is None: hi = len(order)
    k = lo
    while k <= hi:
        if feasible(n, doors, task, k, order, delta):
            return k, len(order)
        k += 1
    return None, len(order)

def check(n, doors, task, claimed):
    """return (SAT at claimed, SAT at claimed-1)"""
    order, delta = tracker(n, doors)
    a = feasible(n, doors, task, claimed, order, delta)
    b = feasible(n, doors, task, claimed - 1, order, delta) if claimed > 1 else False
    return a, b, len(order)
