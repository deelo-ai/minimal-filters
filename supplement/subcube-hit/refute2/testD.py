"""Own check of Lemma 3.1 (tautology gadget) and the DP composition; exact h by search over point sets
(smart: h = chromatic number of inconsistency graph, by Helly) -- also cross-checked by direct point search."""
import itertools, random
def cons(p, q): return all(a == '*' or b == '*' or a == b for a, b in zip(p, q))
def hit_points(fam, m):
    pts = [''.join(t) for t in itertools.product('01', repeat=m)]
    for h in range(len(fam) + 1):
        for S in itertools.combinations(pts, h):
            if all(any(all(a == '*' or a == b for a, b in zip(p, s)) for s in S) for p in fam): return h
def chrom(fam):
    fam = list(dict.fromkeys(fam)); N = len(fam)
    adj = [[not cons(fam[i], fam[j]) for j in range(N)] for i in range(N)]
    for k in range(1, N + 1):
        colr = [-1] * N
        def rec(i):
            if i == N: return True
            for c in range(k):
                if all(not (adj[i][j] and colr[j] == c) for j in range(i)):
                    colr[i] = c
                    if rec(i + 1): return True
            colr[i] = -1; return False
        if rec(0): return k
    return 0
def gadget(terms, r):
    K = len(terms); occ = [(i, j, pol) for i in range(r) for j, T in enumerate(terms) for (i2, pol) in T if i2 == i]
    fam = []
    for j in range(K): fam.append(''.join(['1' if a == j else '0' for a in range(K)] + ['1' if jj == j else '0' for (_, jj, _) in occ]))
    for y in itertools.product((0, 1), repeat=r):
        fam.append(''.join(['*'] * K + ['*' if y[i] == pol else '0' for (i, _, pol) in occ]))
    return fam, K + len(occ)
def taut(terms, r): return all(any(all(y[i] == p for i, p in T) for T in terms) for y in itertools.product((0, 1), repeat=r))
rng = random.Random(7); n1 = n2 = 0
for _ in range(3000):
    r = rng.randint(1, 4); K = rng.randint(1, 5)
    terms = [[(i, rng.randint(0, 1)) for i in rng.sample(range(r), rng.randint(0, r))] for _ in range(K)]
    if rng.random() < 0.2: terms.append([(0, 1), (0, 0)]); K += 1   # contradictory term
    fam, m = gadget(terms, r)
    h = chrom(fam)
    if m <= 6 and rng.random() < 0.3: assert h == hit_points(fam, m); n2 += 1
    assert h >= K and ((h == K) == taut(terms, r)), (terms, h)
    n1 += 1
print('Lemma 3.1 verified on', n1, 'random DNFs (Helly-chromatic), point-search cross-check on', n2)
# DP composition: G family with selector
def gfam(nv, edges):
    out = []
    for v in range(nv):
        out.append(''.join('0' if v == a else ('1' if v == b else '*') for (a, b) in edges))
    return out
cnt = 0
for _ in range(300):
    nv = rng.randint(3, 6); edges = [(0, 1), (1, 2), (0, 2)] + [e for e in itertools.combinations(range(nv), 2) if e not in [(0,1),(1,2),(0,2)] and rng.random() < 0.5]
    gf = gfam(nv, edges); chi = chrom(gf)
    r = rng.randint(1, 3); K = rng.randint(1, 3)
    terms = [[(i, rng.randint(0, 1)) for i in rng.sample(range(r), rng.randint(1, r))] for _ in range(K)]
    tf, mt = gadget(terms, r); mg = len(edges)
    fam = ['0' + p + '*' * mt for p in gf] + ['1' + '*' * mg + p for p in tf]
    h = chrom(fam)
    assert h == chi + chrom(tf)
    assert (h <= 3 + K) == (chi <= 3 and taut(terms, r))
    cnt += 1
print('DP composition verified on', cnt, 'instances')
