"""From-scratch exact min(F) (union semantics) via product-reachability SAT.
D: k states, complete transitions, one output colour per state.
r[B][q]: (belief B, D-state q) may be reachable.  out[q] must lie in C(B) whenever r[B][q].
Symmetry breaking: pin a clique of pairwise-incompatible beliefs (own BFS over belief pairs)."""
import sys, json, time, itertools, threading, os
SOLVER = os.environ.get("SOLVER", "glucose4")
from collections import deque
from pysat.solvers import Solver
from pysat.card import CardEnc

def load(J):
    n = J["n"]; Y = J["Y"]
    succ = {(int(v), y): frozenset(J["succ"][v].get(y, [])) for v in J["succ"] for y in Y}
    col = {int(v): frozenset(J["col"][v]) for v in J["col"]}
    return n, Y, frozenset(J["V0"]), succ, col

def beliefs(n, Y, V0, succ):
    idx = {V0: 0}; L = [V0]; d = []; word = {0: ()}
    i = 0
    while i < len(L):
        S = L[i]; row = []
        for y in Y:
            T = frozenset(x for v in S for x in succ[(v, y)])
            if not T: row.append(-1); continue
            if T not in idx:
                idx[T] = len(L); L.append(T); word[idx[T]] = word[i] + (y,)
            row.append(idx[T])
        d.append(row); i += 1
    return L, d, word

def incompat(L, d, C):
    m = len(L); Y = range(len(d[0]))
    # pair (i,j) incompatible iff some common suffix leads to disjoint colour sets. backward fixpoint.
    bad = set()
    for i in range(m):
        for j in range(i + 1, m):
            if not (C[i] & C[j]): bad.add((i, j))
    pred = {}
    for i in range(m):
        for j in range(i + 1, m):
            for a in Y:
                x, y = d[i][a], d[j][a]
                if x >= 0 and y >= 0 and x != y:
                    pred.setdefault((min(x, y), max(x, y)), []).append((i, j))
    dq = deque(bad)
    while dq:
        p = dq.popleft()
        for q in pred.get(p, []):
            if q not in bad: bad.add(q); dq.append(q)
    return bad

def greedy_clique(m, bad, tries=200):
    import random
    adj = [set() for _ in range(m)]
    for i, j in bad: adj[i].add(j); adj[j].add(i)
    best = []
    rng = random.Random(1)
    for t in range(tries):
        order = sorted(range(m), key=lambda v: (-len(adj[v]) + (rng.random() * 3 if t else 0)))
        cl = []
        for v in order:
            if all(v in adj[u] for u in cl): cl.append(v)
        if len(cl) > len(best): best = cl
    return best

def solve_k(L, d, C, cols, k, clique, tl):
    m = len(L); A = len(d[0]); top = [0]
    def nv(): top[0] += 1; return top[0]
    t = {(q, a, p): nv() for q in range(k) for a in range(A) for p in range(k)}
    o = {(q, c): nv() for q in range(k) for c in cols}
    r = {(B, q): nv() for B in range(m) for q in range(k)}
    cl = []
    def exactly_one(lits):
        enc = CardEnc.equals(lits=lits, bound=1, top_id=top[0], encoding=1)
        top[0] = max(top[0], enc.nv); cl.extend(enc.clauses)
    for q in range(k):
        for a in range(A): exactly_one([t[q, a, p] for p in range(k)])
        exactly_one([o[q, c] for c in cols])
    for B in range(m):
        for q in range(k):
            for c in cols:
                if c not in C[B]: cl.append([-r[B, q], -o[q, c]])
            for a in range(A):
                B2 = d[B][a]
                if B2 < 0: continue
                for p in range(k): cl.append([-r[B, q], -t[q, a, p], r[B2, p]])
    # start: D-state 0 ... but clique pinning: clique member i must be paired with state i via its word.
    # Track word runs with z variables.
    cl.append([r[0, 0]])
    # words for clique members
    for i, B in enumerate(clique):
        w = WORD[B]
        z = [{q: nv() for q in range(k)} for _ in range(len(w) + 1)]
        cl.append([z[0][0]])
        for s in range(len(w)):
            a = YIDX[w[s]]
            for q in range(k):
                for p in range(k): cl.append([-z[s][q], -t[q, a, p], z[s + 1][p]])
        cl.append([z[len(w)][i]])
    S = Solver(name=SOLVER, bootstrap_with=cl)
    tm = threading.Timer(tl, lambda: S.interrupt()); tm.start()
    t0 = time.time(); res = S.solve_limited(expect_interrupt=True); tm.cancel()
    model = S.get_model() if res else None
    S.delete()
    D = None
    if model:
        ms = set(x for x in model if x > 0)
        D = dict(delta={(q, a): p for (q, a, p), v in t.items() if v in ms},
                 out={q: c for (q, c), v in o.items() if v in ms})
    return res, round(time.time() - t0, 1), D

def verify(L, d, C, D):
    seen = {(0, 0)}; dq = deque(seen)
    while dq:
        B, q = dq.popleft()
        if D["out"][q] not in C[B]: return False
        for a in range(len(d[0])):
            if d[B][a] >= 0:
                s = (d[B][a], D["delta"][q, a])
                if s not in seen: seen.add(s); dq.append(s)
    return True

if __name__ == "__main__":
    J = json.load(open(sys.argv[1])); ks = [int(x) for x in sys.argv[2].split(",")]; tl = float(sys.argv[3])
    n, Y, V0, succ, col = load(J)
    YIDX = {y: i for i, y in enumerate(Y)}
    L, d, WORD = beliefs(n, Y, V0, succ)
    C = [frozenset(c for v in S for c in col[v]) for S in L]
    cols = sorted(set().union(*C))
    bad = incompat(L, d, C)
    clique = greedy_clique(len(L), bad)
    print(json.dumps({"reach": len(L), "clique": len(clique)}), flush=True)
    for k in ks:
        if k < len(clique): print(json.dumps({"k": k, "result": False, "why": "clique"})); continue
        res, tt, D = solve_k(L, d, C, cols, k, clique, tl)
        ok = verify(L, d, C, D) if D else None
        print(json.dumps({"k": k, "result": res, "t": tt, "verified": ok}), flush=True)
