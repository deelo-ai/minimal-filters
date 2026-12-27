"""Independent exact solver (refuter 3): direct SAT for 'exists k-state deterministic
F' output-simulating F', over the reachable info-state space, with BFS symmetry breaking.
Filter given by: n, letters = list of maps v -> set of successors (bitmask), V0 bitmask,
col = list of colour bitmasks per vertex."""
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def post(S, m, n):
    T = 0
    for v in range(n):
        if S >> v & 1: T |= m[v]
    return T

def colset(S, col, n):
    c = 0
    for v in range(n):
        if S >> v & 1: c |= col[v]
    return c

def reach(letters, V0, n):
    seen = {V0}; st = [V0]
    while st:
        S = st.pop()
        for m in letters:
            T = post(S, m, n)
            if T and T not in seen: seen.add(T); st.append(T)
    return sorted(seen)

def solve(letters, V0, col, n, k):
    R = reach(letters, V0, n)
    ncol = max(col).bit_length()
    P = IDPool(); cl = []
    r = lambda S, q: P.id(('r', S, q))
    t = lambda q, y, p: P.id(('t', q, y, p))
    o = lambda q, c: P.id(('o', q, c))
    Y = range(len(letters)); Q = range(k)
    cl.append([r(V0, 0)])
    for q in Q:
        for y in Y:
            lits = [t(q, y, p) for p in Q]
            cl += CardEnc.atmost(lits, 1, vpool=P, encoding=EncType.pairwise).clauses
        cl.append([o(q, c) for c in range(ncol)])
        for c1 in range(ncol):
            for c2 in range(c1): cl.append([-o(q, c1), -o(q, c2)])
    for S in R:
        cs = colset(S, col, n)
        for q in Q:
            cl.append([-r(S, q)] + [o(q, c) for c in range(ncol) if cs >> c & 1])
            for y in Y:
                T = post(S, letters[y], n)
                if not T: continue
                cl.append([-r(S, q)] + [t(q, y, p) for p in Q])
                for p in Q:
                    cl.append([-r(S, q), -t(q, y, p), r(T, p)])
    # BFS symmetry breaking: every state q>=1 has an earlier parent; min parent nondecreasing
    e = lambda p, q: P.id(('e', p, q))  # some transition p->q
    for p in Q:
        for q in Q:
            for y in Y: cl.append([-t(p, y, q), e(p, q)])
            cl.append([-e(p, q)] + [t(p, y, q) for y in Y])
    par = lambda q, p: P.id(('par', q, p))
    u = lambda q: P.id(('u', q))
    cl.append([u(0)])
    for q in range(1, k):
        cl.append([-u(q), u(q-1)])
        for S in R: cl.append([-r(S, q), u(q)])
        for p in Q: cl.append([-e(p, q), u(q)])
        cl.append([-u(q)] + [par(q, p) for p in range(q)])
        for p in range(q):
            cl.append([-par(q, p), e(p, q)])
            for pp in range(p): cl.append([-par(q, p), -e(pp, q)])
            # e(p,q) and no earlier -> par
            cl.append([-e(p, q), par(q, p)] + [e(pp, q) for pp in range(p)])
        for p2 in range(q, k):  # no state >= q is parent of q (BFS: parent index < child)
            pass
    for q in range(1, k - 1):
        for p in range(q):
            for pp in range(p):
                cl.append([-par(q, p), -par(q + 1, pp)])
    # states used (reachable) implicitly: every q>=1 has a parent -> all k states exist; that's fine for <=k? 
    # NOTE: forces exactly k reachable states; monotone in k so test min by scanning k.
    s = Cadical153(bootstrap_with=cl)
    res = s.solve(); s.delete()
    return res, len(R)

if __name__ == '__main__':
    pass
