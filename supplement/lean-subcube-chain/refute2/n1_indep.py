#!/usr/bin/env python3
"""Independent check (refuter 2) of Theorem N1 on small Exp-Tiling instances.

Family F(I) built from the TEXT of supplement/subcube-hit/README.md Sec. 4.2 (binary k, binary code),
and optionally with Gray-coded k (the Lean variant).  We check:
  (1) the 2A P1 patterns 0**/1** (others 111) are pairwise inconsistent  => h >= K;
  (2) SAT(K points hit F) <=> tileable (tileability by an independent row DP).
  (3) optionally, for a few instances, that K-1 points do not suffice even without (1) (pure SAT).
usage: n1_indep.py seed count [gray]
"""
import sys, random, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def gray(x): return x ^ (x >> 1)
def bits(v, w): return [(v >> (w - 1 - i)) & 1 for i in range(w)]  # MSB first

GAMMA = ["0**", "1**", "*0*", "*1*", "**0", "**1", "*01"]
TT = {0: "11*", 1: "1*1"}

def build(n, d, Rh, Rv, t0, kgray):
    b = 1
    while b < max(1, (d - 1).bit_length()): b *= 2
    beta = b.bit_length() - 1
    code = {t: bits(t, b) for t in range(2 ** b)}
    m = 2 * n + beta + 12 * b
    N = 2 ** n
    def blk_off(px, py, k): return 2 * n + beta + 3 * ((px * 2 + py) * b + k)
    def addr_bits(x, y, k):
        kb = bits(gray(k), beta) if kgray else bits(k, beta)
        return bits(gray(x), n) + bits(gray(y), n) + kb
    def act(x, y, k): return (x % 2, y % 2, k)
    fam = set()
    def put(p): fam.add(tuple(p))
    # P1
    for x in range(N):
        for y in range(N):
            for k in range(b):
                for g in GAMMA:
                    p = addr_bits(x, y, k) + [1] * (12 * b)
                    o = blk_off(*act(x, y, k))
                    for r in range(3): p[o + r] = None if g[r] == '*' else int(g[r])
                    put(p)
    def pat(alpha, L):  # alpha: list over address coords; L: list of ((x,y,k), lit)
        p = list(alpha) + [None] * (12 * b)
        used = set()
        for (x, y, k), l in L:
            o = blk_off(*act(x, y, k)); assert o not in used; used.add(o)
            for r in range(3): p[o + r] = None if TT[l][r] == '*' else int(TT[l][r])
        return p
    def sub(u, v): return [a if a == c else None for a, c in zip(u, v)]
    star_k = [None] * beta
    # P2
    for k in range(b):
        put(pat(addr_bits(0, 0, k), [((0, 0, k), code[t0][k])]))
    # P3
    for x in range(N):
        for y in range(N):
            for t in range(d, 2 ** b):
                put(pat(bits(gray(x), n) + bits(gray(y), n) + star_k,
                        [((x, y, k), 1 - code[t][k]) for k in range(b)]))
    # P4/P5
    for t in range(d):
        for u in range(d):
            if not Rh[t][u]:
                for x in range(N - 1):
                    for y in range(N):
                        put(pat(sub(bits(gray(x), n), bits(gray(x + 1), n)) + bits(gray(y), n) + star_k,
                                [((x, y, k), 1 - code[t][k]) for k in range(b)] +
                                [((x + 1, y, k), 1 - code[u][k]) for k in range(b)]))
            if not Rv[t][u]:
                for x in range(N):
                    for y in range(N - 1):
                        put(pat(bits(gray(x), n) + sub(bits(gray(y), n), bits(gray(y + 1), n)) + star_k,
                                [((x, y, k), 1 - code[t][k]) for k in range(b)] +
                                [((x, y + 1, k), 1 - code[u][k]) for k in range(b)]))
    A = N * N * b
    # the 2A disjoint patterns
    disj = []
    for x in range(N):
        for y in range(N):
            for k in range(b):
                for g in ("0**", "1**"):
                    p = addr_bits(x, y, k) + [1] * (12 * b)
                    o = blk_off(*act(x, y, k))
                    for r in range(3): p[o + r] = None if g[r] == '*' else int(g[r])
                    disj.append(tuple(p))
    return m, sorted(fam, key=str), 2 * A, disj

def incons(p, q): return any(a is not None and c is not None and a != c for a, c in zip(p, q))

def tileable(n, d, Rh, Rv, t0):
    N = 2 ** n
    rows = [r for r in itertools.product(range(d), repeat=N)
            if all(Rh[r[i]][r[i + 1]] for i in range(N - 1))]
    cur = {r for r in rows if r[0] == t0}
    for _ in range(N - 1):
        cur = {r2 for r2 in rows if any(all(Rv[r1[i]][r2[i]] for i in range(N)) for r1 in cur)}
        if not cur: return False
    return bool(cur)

def sat_hit(m, fam, K, disj=None):
    """Is there a set of <= K points hitting all of fam?  K slots; if disj given, slot j must hit disj[j]."""
    s = Cadical153()
    v = lambda j, i: j * m + i + 1
    top = K * m
    for p in fam:
        lits = []
        for j in range(K):
            top += 1; a = top; lits.append(a)
            for i, c in enumerate(p):
                if c is not None: s.add_clause([-a, v(j, i) if c else -v(j, i)])
        s.add_clause(lits)
    if disj:
        for j, p in enumerate(disj):
            for i, c in enumerate(p):
                if c is not None: s.add_clause([v(j, i) if c else -v(j, i)])
    r = s.solve(); s.delete(); return r

def main():
    seed, cnt = int(sys.argv[1]), int(sys.argv[2]); kg = len(sys.argv) > 3 and sys.argv[3] == 'gray'
    pure = len(sys.argv) > 4
    R = random.Random(seed)
    stats = {}
    for it in range(cnt):
        n = R.choice([1, 1, 2]); d = R.choice([1, 2, 2, 3, 4])
        dens = R.choice([0.5, 0.7, 0.9])
        Rh = [[R.random() < dens for _ in range(d)] for _ in range(d)]
        Rv = [[R.random() < dens for _ in range(d)] for _ in range(d)]
        t0 = R.randrange(d)
        m, fam, K, disj = build(n, d, Rh, Rv, t0, kg)
        assert all(incons(disj[i], disj[j]) for i in range(len(disj)) for j in range(i))
        assert all(p in set(fam) for p in disj)
        til = tileable(n, d, Rh, Rv, t0)
        hk = sat_hit(m, fam, K, disj)
        ok = (hk == til)
        extra = ''
        if pure and K <= 16:
            hkm1 = sat_hit(m, fam, K - 1)
            hk2 = sat_hit(m, fam, K)
            extra = f' pureSAT(K-1)={hkm1} pureSAT(K)={hk2}'
            ok = ok and (not hkm1) and hk2 == til
        key = (n, d, til); stats[key] = stats.get(key, 0) + 1
        print(f'it={it} n={n} d={d} m={m} |F|={len(fam)} K={K} tileable={til} hitK={hk} {"OK" if ok else "MISMATCH"}{extra}', flush=True)
        if not ok: print('COUNTEREXAMPLE', n, d, Rh, Rv, t0)
    print('summary', sorted(stats.items()))

main()
