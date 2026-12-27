"""Round-2: thm:B check on larger random acyclic SSO filters (7..11 vertices, |Y| in 1..3)."""
import sys, random
from filt import *
from pipeline import binarise
from sat import apta_sat
def exact_min(F, lo=1, hi=200):
    k = lo
    while k <= hi:
        r, info = apta_sat(F, k)
        if r: return k
        k += 1
    return None
def rand_sso(rng, nv, ny, nc, pe):
    while True:
        F = mk()
        for v in range(nv): add_v(F, v, rng.randrange(nc))
        Ys = ['y%d' % i for i in range(ny)]
        for v in range(nv):
            for y in Ys:
                for w in range(v+1, nv):
                    if rng.random() < pe: add_e(F, v, y, w)
        F['V0'] = [0] + ([1] if rng.random() < 0.3 else [])
        rs, _ = reached(F)
        if is_sso(F, list(rs)) and len(rs) >= 4: return F
seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); cnt = {}; hist = {}
for it in range(N):
    lo_v, hi_v = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (7, 11)
    nv = rng.randint(lo_v, hi_v); ny = rng.randint(1, 3); nc = rng.choice([2, 3]) if len(sys.argv) <= 5 else int(sys.argv[5])
    F = rand_sso(rng, nv, ny, nc, rng.choice([0.15, 0.25]))
    F['Y'] = set(F['Y']) or {'y0'}
    mG = exact_min(F)
    B, _, m = binarise(F)
    rlo, _ = apta_sat(B, m*mG)          # must be UNSAT
    rhi, _ = apta_sat(B, m*mG + 1)      # must be SAT
    ok = (rlo is False) and bool(rhi)
    hist[mG] = hist.get(mG, 0) + 1
    print(f"|V|={nv} |Y|={len(F['Y'])} min(G)={mG} Bin: UNSAT@{m*mG}={rlo is False} SAT@{m*mG+1}={bool(rhi)}", 'OK' if ok else 'FAIL', flush=True)
    cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt, 'min(G) histogram', hist)
