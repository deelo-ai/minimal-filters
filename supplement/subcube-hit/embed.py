"""Construction F_N of the subcube-hitting embedding (Theorem B) and its exact check.
usage: python3 embed.py SEED COUNT m n [nondet]"""
import sys, random, itertools, time
from core import *

def build(m, n, fam, nondet=False):
    """fam: list of patterns (strings over 0,1,* of length m).  NFA N = trie of fam
    (optionally two parallel copies -> genuinely nondeterministic)."""
    # NFA states: (copy, prefix); level = len(prefix)
    copies = [0, 1] if nondet else [0]
    prefs = set()
    for p in fam:
        for t in range(m + 1): prefs.add(p[:t])
    Nst = [(c, w) for c in copies for w in sorted(prefs)]
    Ntr = {}
    for (c, w) in Nst:
        if len(w) < m:
            for a in '01*':
                if w + a in prefs: Ntr.setdefault(((c, w), a), []).append((c, w + a))
    Nfin = [(c, p) for c in copies for p in fam]
    Ninit = [(c, '') for c in copies]
    V = {}
    def vid(x):
        if x not in V: V[x] = len(V)
        return V[x]
    d = {}
    def add(u, y, v): d.setdefault((vid(u), y), set()).add(vid(v))
    Y = ['0', '1', '*', '#', 'K'] + [f'q{i}' for i in range(1, m + 1)] + [f'r{j}' for j in range(1, n + 1)] + [f'k{e}' for e in range(n + 1)]
    for t in range(m):
        for a in '01*': add(('clk', t), a, ('clk', t + 1))
    add(('clk', m), '#', ('lam', 0))
    for t in range(m + 1): add(('clk', t), 'K', ('o', 1))
    for (q, a), qs in Ntr.items():
        for q2 in qs:
            add(('z', q), a, ('z', q2))
            if a in '01': add(('z', q), a, ('tok', q2, len(q2[1]), int(a)))
    for q in Nst:
        for i in range(1, len(q[1]) + 1):
            for b in (0, 1):
                for a in '01*':
                    for q2 in Ntr.get((q, a), []): add(('tok', q, i, b), a, ('tok', q2, i, b))
                if q in Nfin: add(('tok', q, i, b), '#', ('l', 0, i, b))
    for e in range(n + 1):
        for i in range(1, m + 1):
            for b in (0, 1):
                add(('l', e, i, b), f'q{i}', ('o', b))
                if e < n:
                    for c in '01': add(('l', e, i, b), c, ('l', e + 1, i, b))
        add(('lam', e), 'K', ('o', 0))
        for e2 in range(n + 1): add(('lam', e), f'k{e2}', ('o', 1 if e2 == e else 0))
        if e < n:
            for c in '01':
                add(('lam', e), c, ('lam', e + 1)); add(('lam', e), c, ('reg', e + 1, e + 1, int(c)))
        for j in range(1, e + 1):
            for c in (0, 1):
                add(('reg', e, j, c), f'r{j}', ('o', c))
                if e < n:
                    for c2 in '01': add(('reg', e, j, c), c2, ('reg', e + 1, j, c))
    vid(('o', 0)); vid(('o', 1))
    col = [0] * len(V)
    col[V[('o', 0)]] = 1; col[V[('o', 1)]] = 2
    V0 = [vid(('clk', 0))] + [vid(('z', q)) for q in Ninit]
    col = [0] * len(V); col[V[('o', 0)]] = 1; col[V[('o', 1)]] = 2
    return Filter(len(V), Y, d, col, V0)

def consistent(p, s): return all(c == '*' or c == x for c, x in zip(p, s))

def hit(m, fam):
    pts = [''.join(t) for t in itertools.product('01', repeat=m)]
    for h in range(0, len(pts) + 1):
        for S in itertools.combinations(pts, h):
            if all(any(consistent(p, s) for s in S) for p in fam): return h

if __name__ == '__main__':
    seed, cnt, m, n = map(int, sys.argv[1:5]); nondet = len(sys.argv) > 5
    rng = random.Random(seed)
    T = 2 ** (n + 1) - 1; Pmax = (3 ** (m + 1) - 1) // 2
    allp = [''.join(t) for t in itertools.product('01*', repeat=m)]
    for it in range(cnt):
        fam = sorted(rng.sample(allp, rng.randint(1, min(len(allp), 6))))
        h = hit(m, fam)
        F = build(m, n, fam, nondet)
        order, tr = cells(F)
        assert is_sso(F, order)
        B = bad(F); reach = reachable_vertices(order)
        t0 = time.time()
        lo = h * T + 3
        lower_ok = not cover_sat(F, lo - 1, B, reach)
        mn = minimize(lambda k: cover_sat(F, k, B, reach), lo=lo)
        P = mn - h * T - 2
        print(f'fam={fam} h={h} |V|={F.n} cells={len(order)} min={mn} = h*T+2+P with T={T}, P={P} (Pmax={Pmax}) lowerUNSAT@{lo-1}={lower_ok} floor((min-3)/T)={(mn-3)//T} {time.time()-t0:.1f}s', flush=True)
        assert 1 <= P <= Pmax and lower_ok
