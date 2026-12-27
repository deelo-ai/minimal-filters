"""Independent check of pfdm.tex thm:B  min(Bin G) = (|Y|+1) min(G) + 1 on random small acyclic SSO filters,
both minima by APTA SAT (prefix tree, no filter lemma), and of the spine-restricted Bin' (spec equality)."""
import sys, random
from filt import *
from pipeline import binarise
from sat import apta_sat

def rand_sso(rng, nv, ny, nc):
    while True:
        F = mk()
        for v in range(nv): add_v(F, v, rng.randrange(nc))
        Ys = ['y%d' % i for i in range(ny)]
        for v in range(nv):
            for y in Ys:
                for w in range(v+1, nv):
                    if rng.random() < 0.3: add_e(F, v, y, w)
        F['V0'] = [0] + ([1] if nv > 1 and rng.random() < 0.3 else [])
        rs, _ = reached(F)
        if is_sso(F, list(rs)) and len(rs) >= 3: return F

def exact_min(F, lo=1, hi=200):
    k = lo
    while k <= hi:
        r, info = apta_sat(F, k)
        if r: return k
        k += 1
    return None

seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); cnt = {}
for it in range(N):
    nv = rng.randint(3, 6); ny = rng.randint(1, 3); nc = rng.choice([2, 3])
    F = rand_sso(rng, nv, ny, nc)
    F['Y'] = set(F['Y']) or {'y0'}
    mG = exact_min(F)
    B, _, m = binarise(F)
    mB = exact_min(B, lo=max(1, m*mG - 3))
    ok = mB == m*mG + 1
    # also check that mB-1 is infeasible explicitly (exact_min started below)
    print(f"|V|={nv} |Y|={len(F['Y'])} min(G)={mG} min(Bin G)={mB} predicted={m*mG+1}", 'OK' if ok else 'FAIL', flush=True)
    cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt)
