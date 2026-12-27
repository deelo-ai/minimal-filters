import sys, random
from filt import *
from build_F import build_F, K_strings, hct_solve
from tiling import *
from sat import cover_sat, apta_sat
seed, N, n, Tmax, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(seed); cnt = {}
for it in range(N):
    T = rng.randint(1, Tmax); p = rng.choice([0.5, 0.7, 0.9])
    Rh, Rv, t0 = rand_tiling(T, p, rng)
    til = tiling_solve(T, Rh, Rv, t0, n)
    l, A, Forb, Bad = to_hct(T, Rh, Rv, t0, n)
    F, k, P = build_F(l, T, A, Forb, Bad)
    rs, _ = reached(F); sets = list(rs)
    KS = []
    for s in K_strings(l, T):
        S = frozenset(F['V0'])
        for y in s: S = post(F, S, y)
        KS.append(S)
    isb = bad_pairs(F)
    cl = all(sets_conflict(isb, KS[i], KS[j]) for i in range(k) for j in range(i+1, k))
    r, info = cover_sat(F, k, sb_strings=KS, reached_sets=sets)
    line = f"n={n} T={T} |R|={len(A[0])} |V|={len(F['col'])} k={k} tiling={bool(til)} Kclique={cl} sso={is_sso(F,sets)} amb(P)={ambiguous(F,P)[0]} cover@k={r} ({info['time']}s)"
    ok = cl and r == bool(til)
    if 'apta' in mode:
        r1, i1 = apta_sat(F, k); line += f" APTA@k={r1} nodes={i1['n']}"; ok = ok and r1 == bool(til)
    print(line, 'OK' if ok else 'FAIL', flush=True); cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt)
