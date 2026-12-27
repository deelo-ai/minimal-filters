"""Independent check of Prop 3.1 (Exp-Tiling -> HCT via Gray codes) using SAT on both sides, n=1..4."""
import random, itertools, sys
from pysat.solvers import Glucose4

def dfa_type(g, n):
    # DFA state while reading MSB first: (pos, prevbit, run of trailing ones of decoded prefix, saved beta_a, allzero)
    st = (0, 0, 0, None, True)
    for x in g:
        pos, prev, run, ba, z = st
        if pos == n: prev, run = 0, 0   # start b-part
        bit = prev ^ x
        run = run + 1 if bit == 1 else 0
        z = z and x == 0
        pos += 1
        if pos == n: ba = (n - run) if run < n else None
        st = (pos, bit, run, ba, z)
    pos, prev, run, ba, z = st
    bb = (n - run) if run < n else None
    return (ba, bb, z)

def G(i, n): v = i ^ (i >> 1); return tuple((v >> (n - 1 - p)) & 1 for p in range(n))

def tiling_sat(n, T, Rh, Rv, t0):
    N = 2 ** n; S = Glucose4(); x = lambda i, j, t: 1 + (i * N + j) * T + t
    for i in range(N):
        for j in range(N):
            S.add_clause([x(i, j, t) for t in range(T)])
            for a, b in itertools.combinations(range(T), 2): S.add_clause([-x(i, j, a), -x(i, j, b)])
            for a in range(T):
                for b in range(T):
                    if i + 1 < N and (a, b) not in Rv: S.add_clause([-x(i, j, a), -x(i + 1, j, b)])
                    if j + 1 < N and (a, b) not in Rh: S.add_clause([-x(i, j, a), -x(i, j + 1, b)])
    S.add_clause([x(0, 0, t0)]); r = S.solve(); S.delete(); return r

def hct_sat(n, T, Rh, Rv, t0):
    l = 2 * n; addrs = list(itertools.product((0, 1), repeat=l)); idx = {g: m for m, g in enumerate(addrs)}
    ty = {g: dfa_type(g, n) for g in addrs}
    def forb(t, r, s, r2, k):
        if k <= n:
            return (r[0] == k and (t, s) not in Rv) or (r2[0] == k and (s, t) not in Rv)
        kk = k - n
        return (r[1] == kk and (t, s) not in Rh) or (r2[1] == kk and (s, t) not in Rh)
    S = Glucose4(); x = lambda g, t: 1 + idx[g] * T + t
    for g in addrs:
        S.add_clause([x(g, t) for t in range(T)])
        for a, b in itertools.combinations(range(T), 2): S.add_clause([-x(g, a), -x(g, b)])
        if ty[g][2]:
            for t in range(T):
                if t != t0: S.add_clause([-x(g, t)])
        for k in range(1, l + 1):
            h = list(g); h[k - 1] ^= 1; h = tuple(h)
            for t in range(T):
                for s in range(T):
                    if forb(t, ty[g], s, ty[h], k): S.add_clause([-x(g, t), -x(h, s)])
    r = S.solve(); S.delete(); return r

# sanity: Gray adjacency and beta
for n in range(1, 6):
    for i in range(2 ** n - 1):
        a, b = G(i, n), G(i + 1, n); d = [p for p in range(n) if a[p] != b[p]]
        assert len(d) == 1 and dfa_type(a + a, n)[0] == d[0] + 1
    assert dfa_type(G(2 ** n - 1, n) * 2, n)[0] is None
rnd = random.Random(int(sys.argv[1])); from collections import Counter; c = Counter(); bad = 0
for it in range(int(sys.argv[2])):
    n = rnd.choice([1, 2, 3, 4]); T = rnd.choice([2, 3, 4]); p = rnd.choice([0.4, 0.55, 0.7, 0.85])
    Rh = {(a, b) for a in range(T) for b in range(T) if rnd.random() < p}
    Rv = {(a, b) for a in range(T) for b in range(T) if rnd.random() < p}
    a1 = tiling_sat(n, T, Rh, Rv, 0); a2 = hct_sat(n, T, Rh, Rv, 0)
    c[(n, a1)] += 1; bad += a1 != a2
print(dict(c), 'mismatches', bad)
