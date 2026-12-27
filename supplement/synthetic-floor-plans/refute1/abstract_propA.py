"""Independent from-scratch test of Proposition A on abstract corridor-with-offices worlds
(arbitrary c-graphs incl. multi-edges, self-loops, isolated segments, disconnected graphs).
Checks (1) the 2-state estimator D by product search; (2) min>=2 via a 1-state test;
(3) for small worlds, exact min by brute force over all DFAs with <=3 states (to explore no-pair)."""
import random, itertools, json
from collections import deque

def world(rng):
    ns = rng.randint(1, 9)
    S = list(range(ns)); E = []
    for _ in range(rng.randint(0, 2*ns)):
        E.append((rng.randrange(ns), rng.randrange(ns)))  # may be self-loop / multi
    P = [s for s in S if rng.random() < 0.5]
    m = {p: ns + i for i, p in enumerate(P)}
    V = ns + len(P)
    succ = {('c', v): set() for v in range(V)}; succ.update({('o', v): set() for v in range(V)})
    for a, b in E: succ[('c', a)].add(b); succ[('c', b)].add(a)
    for p, o in m.items(): succ[('o', p)].add(o); succ[('o', o)].add(p)
    return ns, E, P, m, V, succ

def post(B, y, succ): return frozenset(x for v in B for x in succ[(y, v)])

def beliefs(V, succ):
    st = frozenset(range(V)); seen = {st}; dq = deque([st]); edges = {}
    while dq:
        B = dq.popleft()
        for y in 'co':
            T = post(B, y, succ)
            if T:
                edges[(B, y)] = T
                if T not in seen: seen.add(T); dq.append(T)
    return st, seen, edges

def check_D(D, out, V, succ):
    start = (frozenset(range(V)), 0); seen = {start}; dq = deque([start])
    while dq:
        B, q = dq.popleft()
        if out[q] not in B: return False
        for y in 'co':
            T = post(B, y, succ)
            if T:
                n = (T, D[(q, y)])
                if n not in seen: seen.add(n); dq.append(n)
    return True

def min_upto(V, succ, kmax):
    # brute force: all complete DFAs with k states over {c,o}, outputs in regions
    for k in range(1, kmax+1):
        for trans in itertools.product(range(k), repeat=2*k):
            D = {(q, y): trans[2*q + i] for q in range(k) for i, y in enumerate('co')}
            if D[(0,'c')] > 1 and k>1: pass
            # outputs: choose per state; prune by checking via search with sets
            # compute for each D-state the family of beliefs it meets; output must hit all
            start = (frozenset(range(V)), 0); seen = {start}; dq = deque([start])
            while dq:
                B, q = dq.popleft()
                for y in 'co':
                    T = post(B, y, succ)
                    if T:
                        n = (T, D[(q, y)])
                        if n not in seen: seen.add(n); dq.append(n)
            ok = True
            for q in range(k):
                fam = [B for (B, r) in seen if r == q]
                if fam and not frozenset.intersection(*fam): ok = False; break
            if ok: return k
    return None

rng = random.Random(12345)
stats = {"worlds": 0, "pair": 0, "D_ok": 0, "lb_ok": 0, "nopair_min": {}}
fails = []
for it in range(4000):
    ns, E, P, m, V, succ = world(rng)
    stats["worlds"] += 1
    Ps = set(P)
    pair = next(((a, b) for a, b in E if a != b and a in Ps and b in Ps), None)
    if pair:
        stats["pair"] += 1
        a, b = pair
        D = {(q, 'c'): 0 for q in (0, 1)}; D.update({(q, 'o'): 1 - q for q in (0, 1)})
        if check_D(D, {0: a, 1: m[a]}, V, succ): stats["D_ok"] += 1
        else: fails.append(("D", ns, E, P))
        if min_upto(V, succ, 1) is None: stats["lb_ok"] += 1
        else: fails.append(("lb", ns, E, P))
    elif V <= 8 and it % 4 == 0:
        k = min_upto(V, succ, 3)
        stats["nopair_min"][str(k)] = stats["nopair_min"].get(str(k), 0) + 1
print(json.dumps(stats)); print("fails", fails[:5])
