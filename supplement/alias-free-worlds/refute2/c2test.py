"""Refuter 2: independent test of Corollary C2 (acyclic beam graphs, k=1).
Random reversible forests: rooms 0..n-1, each tree edge gets a label; directional model
(letter z: u->v, letter zbar: v->u) or undirected (involution z: u<->v). Injectivity enforced.
Compare minimal antichain of achievable answer unions C(w) (brute force over alive sets)
with the C2 formula masks  c(a) | OR_{y in Sup(x)} c(delta_{p_a}(y)).
Also test option CYC=1: add one extra edge (creating a cycle) -> formula expected to fail sometimes.
Usage: python3 c2test.py SEED N [cyc]
"""
import sys, random
from collections import deque

def minimal(masks):
    ms = sorted(set(masks), key=lambda m: bin(m).count('1'))
    out = []
    for m in ms:
        if not any((o & m) == o for o in out): out.append(m)
    return frozenset(out)

def gen(rng, cyc):
    n = rng.randint(3, 13)
    und = rng.random() < 0.5
    nl = rng.randint(1, 4)
    L = nl if und else 2 * nl
    delta = [dict() for _ in range(L)]
    def add(u, v):
        for _ in range(30):
            z = rng.randrange(nl)
            if und:
                if u in delta[z] or v in delta[z] or u == v: continue
                delta[z][u] = v; delta[z][v] = u; return True
            else:
                a, b = 2 * z, 2 * z + 1
                if u in delta[a] or v in delta[b]: continue
                delta[a][u] = v; delta[b][v] = u; return True
        return False
    # random forest
    for v in range(1, n):
        if rng.random() < 0.85:
            add(rng.randrange(v), v)
    if cyc:
        for _ in range(rng.randint(2, 6)):
            u, v = rng.sample(range(n), 2); add(u, v)
    ncol = rng.randint(2, 4)
    col = []
    for v in range(n):
        m = 0
        for c in range(ncol):
            if rng.random() < 0.4: m |= 1 << c
        col.append(m or (1 << rng.randrange(ncol)))
    V0 = rng.sample(range(n), rng.randint(1, min(n, 6)))
    return n, delta, col, V0

def brute(n, delta, col, V0):
    s0 = frozenset(V0); seen = {s0}; dq = deque([s0]); masks = []
    while dq:
        A = dq.popleft()
        if A:
            m = 0
            for a in A: m |= col[a]
            masks.append(m)
        for d in delta:
            B = frozenset(d[a] for a in A if a in d)
            if B not in seen: seen.add(B); dq.append(B)
    return minimal(masks)

def formula(n, delta, col, V0):
    masks = []
    for x in V0:
        # tree paths from x
        p = {x: []}; dq = deque([x])
        while dq:
            a = dq.popleft()
            for z, d in enumerate(delta):
                if a in d and d[a] not in p: p[d[a]] = p[a] + [z]; dq.append(d[a])
        comp = set(p)
        def killable(y):
            seen = {(x, y)}; dq = deque([(x, y)])
            while dq:
                a, b = dq.popleft()
                for d in delta:
                    if a in d:
                        if b not in d: return True
                        s = (d[a], d[b])
                        if s not in seen: seen.add(s); dq.append(s)
            return False
        sup = [y for y in V0 if not killable(y)]
        for a in comp:
            m = col[a]
            for y in sup:
                b = y
                for z in p[a]: b = delta[z][b]  # must be defined
                m |= col[b]
            masks.append(m)
    return minimal(masks)

def main():
    seed, N = int(sys.argv[1]), int(sys.argv[2]); cyc = len(sys.argv) > 3
    rng = random.Random(seed); mism = 0; err = 0
    for i in range(N):
        w = gen(rng, cyc)
        b = brute(*w)
        try:
            f = formula(*w)
        except KeyError:
            err += 1; continue
        if b != f:
            mism += 1
            if not cyc: print("MISMATCH", w, b, f)
    print(f"seed={seed} N={N} cyc={cyc} mismatches={mism} undefined_path_errors={err}")

main()
