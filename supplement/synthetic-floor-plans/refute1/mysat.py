"""From-scratch SAT minimiser for Zhang-Shell union semantics (deterministic output-simulating
filter).  Usage: python3 mysat.py 'SPEC_JSON' kmax"""
import sys, json, time
sys.path.insert(0, '..')
from collections import deque
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import analyse

def beliefs(F):
    Y = sorted(F.Y, key=str)
    succ = {}
    for v in F.V:
        for y in Y:
            succ[(v, y)] = F._succ[v].get(y, frozenset())
    b0 = frozenset(F.V0); idx = {b0: 0}; L = [b0]; E = {}; dq = deque([b0])
    while dq:
        B = dq.popleft()
        for y in Y:
            T = frozenset(x for v in B for x in succ[(v, y)])
            if T:
                if T not in idx: idx[T] = len(L); L.append(T); dq.append(T)
                E[(idx[B], y)] = idx[T]
    C = [frozenset(c for v in B for c in F.c[v]) for B in L]
    return L, E, C, Y

def feasible(L, E, C, Y, cols, k, tl=120):
    pool = IDPool(); cl = []
    r = lambda b, q: pool.id(('r', b, q)); t = lambda q, y, p: pool.id(('t', q, y, p)); o = lambda q, c: pool.id(('o', q, c))
    cl.append([r(0, 0)])
    for q in range(k):
        for y in Y:
            lits = [t(q, y, p) for p in range(k)]
            cl += CardEnc.equals(lits, 1, vpool=pool, encoding=EncType.pairwise).clauses
        lits = [o(q, c) for c in cols]
        cl += CardEnc.equals(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for b in range(len(L)):
        for q in range(k):
            for c in cols:
                if c not in C[b]: cl.append([-r(b, q), -o(q, c)])
            for y in Y:
                if (b, y) in E:
                    b2 = E[(b, y)]
                    for p in range(k): cl.append([-r(b, q), -t(q, y, p), r(b2, p)])
    s = Cadical153(bootstrap_with=cl)
    res = s.solve(); s.delete(); return res

if __name__ == "__main__":
    spec = json.loads(sys.argv[1]); kmax = int(sys.argv[2]); kmin = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    F, w = analyse.build(spec)
    L, E, C, Y = beliefs(F); cols = sorted({c for x in C for c in x}, key=str)
    out = {"spec": spec, "reach": len(L)}
    t0 = time.time()
    for k in range(kmin, kmax + 1):
        if feasible(L, E, C, Y, cols, k):
            out["min"] = k; break
        out["unsat_at"] = k
    out["t"] = round(time.time() - t0, 1)
    print(json.dumps(out))
