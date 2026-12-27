"""N1 families (sso-upper Theorem N1): exact h and tau* on random tiling instances.
Shows tau* does not separate YES from NO and h <= 3K/2 always (Proposition 4).
usage: python3 test_n1.py SEED COUNT n maxtiles"""
import sys, random
import numpy as np
from scipy.optimize import linprog
import n1gen as G

def tau_star_cand(fam, pts):
    fam = list(fam)
    A = np.zeros((len(fam), len(pts)))
    for i, p in enumerate(fam):
        for j, s in enumerate(pts):
            if G.consistent(p, s): A[i, j] = 1
    r = linprog(np.ones(len(pts)), A_ub=-A, b_ub=-np.ones(len(fam)), bounds=(0, None), method='highs')
    assert r.status == 0
    return r.fun

def cheat_cover(inst):
    """3 points per address: pair(0) and the all-ones active block."""
    pts = []
    for (x, y, k), a in G.addresses(inst):
        act = inst.blk(x % 2, y % 2, k)
        for w in ('110', '001', '111'):
            pts.append(a + ''.join(w if i == act else '111' for i in range(4 * inst.b)))
    return pts

if __name__ == '__main__':
    seed, cnt, n, maxd = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    rows = []
    for it in range(cnt):
        inst = G.rand_inst(rng, n, maxd)
        fam = G.family_semantic(inst)
        K = 2 * 4 ** n * inst.b
        cand = G.candidates(inst)
        h = G.h_exact(fam, cand)
        t = tau_star_cand(fam, cand)
        te = G.tiling_exists(inst)
        ch = cheat_cover(inst)
        cheat_ok = all(any(G.consistent(p, s) for s in ch) for p in fam)
        assert cheat_ok and len(ch) == 3 * K // 2
        assert h >= K and (h == K) == te
        rows.append((te, K, h, t))
        print(f'n={n} d={inst.d} b={inst.b} K={K} h={h} tau*={t:.4f} tau*/K={t/K:.4f} h/K={h/K:.4f} tiling={te}', flush=True)
    yes = [r for r in rows if r[0]]; no = [r for r in rows if not r[0]]
    f = lambda L, i: (min(r[i] / r[1] for r in L), max(r[i] / r[1] for r in L)) if L else None
    print('SUMMARY YES', len(yes), 'h/K range', f(yes, 2), 'tau*/K range', f(yes, 3))
    print('SUMMARY NO ', len(no), 'h/K range', f(no, 2), 'tau*/K range', f(no, 3))
    print('3K/2-point cheat cover valid on all', cnt)
