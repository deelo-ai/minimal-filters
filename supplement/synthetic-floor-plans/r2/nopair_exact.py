"""From-scratch check of the no-pair case of Theorem A'.
Worlds: segments 0..ns-1 with a c-graph E (connected, simple unless --loops), offices attached by
o-doors (single-door offices, at most one per segment, P independent in E).  Identity task,
V0 = all, anonymous undirected sensing.  Decide min(F) exactly with a direct SAT encoding
(transitions t[q][y], outputs out[q], reach[B][q] over-approximation)."""
import sys, itertools, random, json
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def world(ns, E, P, multi=None):
    # regions: segments 0..ns-1, offices ns.. ; returns succ dict per letter
    offs = {}
    nxt = ns
    if multi is None:
        for p in P: offs[nxt] = [p]; nxt += 1
    else:
        for doors in multi: offs[nxt] = list(doors); nxt += 1
    n = nxt
    sc = {v: set() for v in range(n)}; so = {v: set() for v in range(n)}
    for (u, v) in E: sc[u].add(v); sc[v].add(u)
    for o, ds in offs.items():
        for p in ds: so[o].add(p); so[p].add(o)
    return n, {'c': sc, 'o': so}

def beliefs(n, succ):
    V0 = frozenset(range(n)); idx = {V0: 0}; L = [V0]; d = []
    i = 0
    while i < len(L):
        S = L[i]; row = {}
        for y in 'co':
            T = frozenset(x for v in S for x in succ[y][v])
            if T:
                if T not in idx: idx[T] = len(L); L.append(T)
                row[y] = idx[T]
        d.append(row); i += 1
    return L, d

def exists_k(n, L, d, k):
    cnt = [0]
    def new(): cnt[0] += 1; return cnt[0]
    t = {(q, y, r): new() for q in range(k) for y in 'co' for r in range(k)}
    out = {(q, x): new() for q in range(k) for x in range(n)}
    R = {(b, q): new() for b in range(len(L)) for q in range(k)}
    s = Solver(name='glucose4')
    def exactly1(lits):
        enc = CardEnc.equals(lits=lits, bound=1, top_id=cnt[0], encoding=EncType.pairwise)
        for c in enc.clauses: s.add_clause(c)
    for q in range(k):
        for y in 'co': exactly1([t[q, y, r] for r in range(k)])
        exactly1([out[q, x] for x in range(n)])
    s.add_clause([R[0, 0]])
    for b in range(len(L)):
        for q in range(k):
            s.add_clause([-R[b, q]] + [out[q, x] for x in L[b]])
            for y, b2 in d[b].items():
                for r in range(k):
                    s.add_clause([-R[b, q], -t[q, y, r], R[b2, r]])
    ok = s.solve(); s.delete(); return ok

def minF(n, succ, kmax=6):
    L, d = beliefs(n, succ)
    for k in range(1, kmax + 1):
        if exists_k(n, L, d, k): return k, len(L)
    return None, len(L)

def connected(ns, E):
    adj = {v: set() for v in range(ns)}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen) == ns

def indep(P, E):
    return all(not (u in P and v in P) for u, v in E)

if __name__ == '__main__':
    mode = sys.argv[1]
    from collections import Counter
    res = Counter(); ex = {}
    if mode == 'exh':
        for ns in range(2, int(sys.argv[2]) + 1):
            pairs = list(itertools.combinations(range(ns), 2))
            for m in range(len(pairs) + 1):
                for E in itertools.combinations(pairs, m):
                    if not connected(ns, E): continue
                    for r in range(1, ns):
                        for P in itertools.combinations(range(ns), r):
                            if not indep(set(P), E): continue
                            n, succ = world(ns, E, P)
                            k, nb = minF(n, succ)
                            res[(ns, k)] += 1
                            if k != 3: ex[str((ns, E, P))] = (k, nb)
    else:  # random sparse/dense, larger, possibly multi-door offices
        rng = random.Random(int(sys.argv[2])); N = int(sys.argv[3])
        for _ in range(N):
            ns = rng.randint(3, 10)
            # random connected graph: spanning tree + extras
            E = set()
            for v in range(1, ns): E.add((rng.randrange(v), v))
            for _ in range(rng.randint(0, ns)):
                u, v = rng.sample(range(ns), 2); E.add((min(u, v), max(u, v)))
            E = sorted(E)
            # P: random independent set
            order = list(range(ns)); rng.shuffle(order); P = set()
            for v in order:
                if rng.random() < 0.6 and all(not ((v == a and b in P) or (v == b and a in P)) for a, b in E): P.add(v)
            if not P: continue
            multi = None
            if rng.random() < 0.5:   # multi-door offices / multi-office segments, doors only to P
                Pl = sorted(P); multi = []
                for p in Pl: multi.append([p])
                for _ in range(rng.randint(0, 3)):
                    multi.append(rng.sample(Pl, rng.randint(1, min(3, len(Pl)))))
                for o in multi:
                    if len(Pl) > 1 and rng.random() < 0.3: o.append(rng.choice(Pl))
                multi = [sorted(set(o)) for o in multi]
            n, succ = world(ns, E, P, multi)
            k, nb = minF(n, succ, 8)
            res[(ns, 'multi' if multi else 'single', k)] += 1
            if k != 3: ex[str((ns, E, sorted(P), multi))] = (k, nb)
    print(json.dumps({str(k): v for k, v in sorted(res.items(), key=str)}))
    print('non-3 examples:', len(ex))
    for k, v in list(ex.items())[:10]: print(k, v)
