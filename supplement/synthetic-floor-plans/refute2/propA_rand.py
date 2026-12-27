"""Own random test of Prop A on arbitrary corridor graphs + own exact min for no-pair worlds."""
import random, json, sys
from collections import deque
import minsat

def world(ns, edges, P):
    # vertices: segments 0..ns-1, office of p is ns+i
    succ = {}
    offs = {p: ns + i for i, p in enumerate(sorted(P))}
    n = ns + len(P)
    for v in range(n): succ[(v, 'c')] = set(); succ[(v, 'o')] = set()
    for u, v in edges: succ[(u, 'c')].add(v); succ[(v, 'c')].add(u)
    for p, o in offs.items(): succ[(p, 'o')].add(o); succ[(o, 'o')].add(p)
    succ = {k: frozenset(v) for k, v in succ.items()}
    col = {v: frozenset([str(v)]) for v in range(n)}
    return n, ['c', 'o'], frozenset(range(n)), succ, col, offs

def checkD(n, Y, V0, succ, col, a, ma):
    out = {0: a, 1: ma}
    st = (V0, 0); seen = {st}; dq = deque([st])
    while dq:
        S, q = dq.popleft()
        if out[q] not in S: return False
        for y in Y:
            T = frozenset(x for v in S for x in succ[(v, y)])
            if T:
                s2 = (T, 0 if y == 'c' else 1 - q)
                if s2 not in seen: seen.add(s2); dq.append(s2)
    return True

def exact_min(n, Y, V0, succ, col, kmax=6):
    L, d, W = minsat.beliefs(n, Y, V0, succ)
    minsat.WORD = W; minsat.YIDX = {y: i for i, y in enumerate(Y)}
    C = [frozenset(c for v in S for c in col[v]) for S in L]
    cols = sorted(set().union(*C))
    bad = minsat.incompat(L, d, C); cl = minsat.greedy_clique(len(L), bad, 20)
    for k in range(max(1, len(cl)), kmax + 1):
        res, t, D = minsat.solve_k(L, d, C, cols, k, cl, 60)
        if res:
            assert minsat.verify(L, d, C, D); return k, len(L)
        if res is None: return ('?', k), len(L)
    return ('>', kmax), len(L)

if __name__ != "__main__": raise SystemExit
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
stats = dict(pair=0, pair_ok=0, nopair=0, nopair_min={})
fails = []
for it in range(int(sys.argv[2]) if len(sys.argv) > 2 else 2000):
    ns = rng.randint(2, 9)
    p = rng.random()
    edges = [(u, v) for u in range(ns) for v in range(u + 1, ns) if rng.random() < p]
    if rng.random() < 0.3 and edges: edges.append(rng.choice(edges))  # multi-door
    P = {s for s in range(ns) if rng.random() < rng.random()}
    n, Y, V0, succ, col, offs = world(ns, edges, P)
    pair = next(((a, b) for a, b in edges if a in P and b in P), None)
    if pair:
        stats['pair'] += 1
        a = pair[0]
        if checkD(n, Y, V0, succ, col, a, offs[a]): stats['pair_ok'] += 1
        else: fails.append((ns, edges, sorted(P)))
        if it % 10 == 0:
            k, r = exact_min(n, Y, V0, succ, col)
            if k != 2: fails.append(("minneq2", k, ns, edges, sorted(P)))
    else:
        stats['nopair'] += 1
        k, r = exact_min(n, Y, V0, succ, col)
        key = str(k); stats['nopair_min'][key] = stats['nopair_min'].get(key, 0) + 1
        if k not in (3,) and len(fails) < 30: fails.append(("nopair", k, ns, edges, sorted(P)))
print(json.dumps(stats)); print(json.dumps(fails[:30]))
