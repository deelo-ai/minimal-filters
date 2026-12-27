"""From-scratch verification of Theorem A (dichotomy) on generalised corridor-with-offices worlds.
World: segments 0..ns-1, c-graph E (arbitrary: may be disconnected, have isolated segments,
self-loops when --loops), offices with >=1 o-doors to segments.  P = segments with an o-door.
Prediction (if some P segment has a c-door):
  pair (c-door between two P segments, possibly a self-loop)  -> min = 2, witness D2 (parity);
  no pair                                                      -> min = 3, witness D3(p,q,mp) where
      p minimises the shortest odd walk to P (any non-isolated P segment if no odd walk exists).
Checks: witness valid by product search; exact min by own SAT (nopair_exact.exists_k) on a sample."""
import sys, random, itertools, json
from collections import Counter
from nopair_exact import beliefs, exists_k

def build(ns, E, offices):
    n = ns + len(offices)
    sc = {v: set() for v in range(n)}; so = {v: set() for v in range(n)}
    for u, v in E: sc[u].add(v); sc[v].add(u)
    for i, ds in enumerate(offices):
        o = ns + i
        for p in ds: so[o].add(p); so[p].add(o)
    return n, {'c': sc, 'o': so}

def check_D(n, succ, T, out, q0):
    L, d = beliefs(n, succ)
    seen = {(0, q0)}; st = [(0, q0)]
    while st:
        b, s = st.pop()
        if out[s] not in L[b]: return False
        for y, b2 in d[b].items():
            nx = (b2, T[s, y])
            if nx not in seen: seen.add(nx); st.append(nx)
    return True

def predict(ns, succ):
    P = [v for v in range(ns) if succ['o'][v]]
    adj = succ['c']
    if not any(adj[p] for p in P): return None, None
    pairs = [(a, b) for a in P for b in adj[a] if b in P]
    if pairs:
        a, b = pairs[0]; ma = min(succ['o'][a])
        T = {(0, 'c'): 0, (1, 'c'): 0, (0, 'o'): 1, (1, 'o'): 0}
        return 2, (T, {0: a, 1: ma}, 0)
    # shortest odd walk from each P vertex to P
    Ps = set(P); best = None
    for p in P:
        if not adj[p]: continue
        S = {p}; r = 0; found = None
        for r in range(1, 2 * ns + 2):
            S = {w for v in S for w in adj[v]}
            if r % 2 == 1 and S & Ps: found = r; break
        key = found if found is not None else 10**9
        if best is None or key < best[0]: best = (key, p)
    p = best[1]; q = min(adj[p]); mp = min(succ['o'][p])
    T = {('Y','c'):'Z', ('Z','c'):'Y', ('Y','o'):'X', ('X','o'):'Y', ('Z','o'):'X', ('X','c'):'Z'}
    return 3, (T, {'Y': p, 'Z': q, 'X': mp}, 'Y')

def rand_world(rng, nmax, loops):
    ns = rng.randint(1, nmax)
    E = set()
    dens = rng.choice([0.0, 0.15, 0.3, 0.6])
    for u in range(ns):
        for v in range(u, ns):
            if u == v and not loops: continue
            if rng.random() < (dens if u != v else 0.1): E.add((u, v))
    if rng.random() < 0.5 and ns > 1:   # add a spanning path sometimes
        perm = list(range(ns)); rng.shuffle(perm)
        for i in range(ns - 1): E.add((min(perm[i], perm[i+1]), max(perm[i], perm[i+1])))
    nof = rng.randint(1, ns + 2); offices = []
    for _ in range(nof):
        k = 1 if rng.random() < 0.6 else rng.randint(1, min(3, ns))
        offices.append(sorted(set(rng.sample(range(ns), k))))
    return ns, sorted(E), offices

if __name__ == '__main__':
    seed, N, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    loops = len(sys.argv) > 4 and sys.argv[4] == 'loops'
    rng = random.Random(seed); res = Counter(); bad = []
    for it in range(N):
        ns, E, offices = rand_world(rng, nmax, loops)
        n, succ = build(ns, E, offices)
        k, D = predict(ns, succ)
        if k is None: res['no_P_with_cdoor'] += 1; continue
        ok = check_D(n, succ, *D)
        L, d = beliefs(n, succ)
        exact = None
        if len(L) <= 400:
            lbok = not exists_k(n, L, d, k - 1)
            exact = lbok and ok
        res[(k, 'witness_ok' if ok else 'WITNESS_FAIL', 'exact_ok' if exact else ('skip' if exact is None else 'EXACT_FAIL'))] += 1
        if not ok or exact is False: bad.append((ns, E, offices, k))
    print(json.dumps({str(a): b for a, b in sorted(res.items(), key=str)}))
    print('bad', len(bad), bad[:3])
