import sys, random, time
from filt import *
from build_F import *
from pipeline import *
from sat import cover_sat, greedy_clique
l, T, nR, N, seed = map(int, sys.argv[1:6]); domin = len(sys.argv) > 6
rng = random.Random(seed); cnt = {}
for it in range(N):
    A, Forb, Bad = rand_hct(l, T, nR, rng.choice([0.02, 0.05, 0.1]), rng.choice([0, 0.2]), rng)
    sol = hct_solve(l, T, A, Forb, Bad)
    F, k, P = build_F(l, T, A, Forb, Bad)
    F2, _ = colour_compress(F); FP, Pn = colour_compress(F, P)
    rsP, _ = reached(FP); setsP = list(rsP)
    c1 = joint_spec_equal(F2, FP)[0]
    c2 = is_sso(FP, setsP) and not spine_exact(FP, setsP, frozenset(Pn)) and not local_inj(FP, setsP)
    c3 = not ambiguous(FP, Pn)[0]
    c3s = ambiguous(F2, set(F2['col']))[0]   # sanity: F^2 with all vertices final is ambiguous
    B, _, m = binarise(FP); Bp, PB, _ = binarise(FP, spine=Pn)
    c4 = joint_spec_equal(B, Bp)[0]
    rsB, _ = reached(Bp); setsB = list(rsB)
    c5 = is_sso(Bp, setsB) and not spine_exact(Bp, setsB, frozenset(PB)) and not local_inj(Bp, setsB)
    A0 = {v for v in PB if Bp['col'][v] == 0}; A1 = {v for v in PB if Bp['col'][v] == 1}
    c6 = not ambiguous(Bp, PB)[0] and not ambiguous(Bp, A0)[0] and not ambiguous(Bp, A1)[0]
    # languages of A_j equal colour-j strings: check by joint construction (reached set meets A_j iff colour j)
    c7 = all((len(S & A1) > 0) == (Bp['col'][next(iter(S))] == 1) and (len(S & A0) > 0) == (Bp['col'][next(iter(S))] == 0) for S in setsB)
    c8 = ambiguous(B, set(B['col']))[0]
    line = f"l={l} T={T} HCT={'Y' if sol else 'N'} |FP|={len(FP['col'])} |Bin'|={len(Bp['col'])} m={m} spec(F2)=spec(FP):{c1} FP sso/spine/locinj:{c2} FP unamb:{c3} F2-allfinal amb:{c3s} spec(Bin)=spec(Bin'):{c4} Bin' sso/spine/locinj:{c5} A0,A1,union unamb:{c6} L(Aj)=colour j:{c7} Bin-allfinal amb:{c8}"
    ok = c1 and c2 and c3 and c4 and c5 and c6 and c7
    if domin:
        cl = []
        for st in K_strings(l, T) + [(('!', F['col'][('t', 0)]),)]:
            S = frozenset(FP['V0'])
            for y in st: S = post(FP, S, y)
            cl.append(S)
        isb = bad_pairs(FP)
        assert all(sets_conflict(isb, cl[i], cl[j]) for i in range(len(cl)) for j in range(i+1, len(cl)))
        r1, i1 = cover_sat(FP, k+1, sb_strings=cl, reached_sets=setsP)
        line += f" FPclique={len(cl)} minFP<=k+1:{r1} ({i1.get('time')}s)"
        ok = ok and (r1 == bool(sol)) and len(cl) >= k+1
    print(line, 'OK' if ok else 'FAIL', flush=True); cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt)
