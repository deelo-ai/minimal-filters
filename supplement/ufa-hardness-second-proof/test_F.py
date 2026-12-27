import sys, random, time
from filt import *
from build_F import *
from sat import apta_sat, cover_sat

def run(l, T, nR, N, seed, mode):
    rng = random.Random(seed); res = {}
    for it in range(N):
        pf = rng.choice([0.02, 0.05, 0.1, 0.2]); pb = rng.choice([0, 0.1, 0.3])
        A, Forb, Bad = rand_hct(l, T, nR, pf, pb, rng)
        sol = hct_solve(l, T, A, Forb, Bad)
        F, k, P = build_F(l, T, A, Forb, Bad)
        rs, ed = reached(F); sets = list(rs)
        sso = is_sso(F, sets)
        spn = spine_exact(F, sets, frozenset(P))
        li = local_inj(F, sets)
        amb_spine, _ = ambiguous(F, P)
        amb_all, _ = ambiguous(F, set(F['col']))
        # rigid clique check
        isb = bad_pairs(F)
        Ks = K_strings(l, T)
        assert len(Ks) == k
        KS = []
        for s in Ks:
            S = frozenset(F['V0'])
            for y in s: S = post(F, S, y)
            assert S, s
            KS.append(S)
        clique = all(sets_conflict(isb, KS[i], KS[j]) for i in range(k) for j in range(i+1, k))
        line = f"l={l} T={T} |R|={nR} |V|={len(F['col'])} |sets|={len(sets)} k={k} HCT={'Y' if sol else 'N'} sso={sso} spine_viol={len(spn)} locinj_viol={len(li)} amb(P)={amb_spine} amb(all)={amb_all} Kclique={clique}"
        ok = sso and not spn and not li and not amb_spine and clique
        if 'cover' in mode:
            r, info = cover_sat(F, k, sb_strings=KS, reached_sets=sets)
            line += f" coverSAT@k={r}({info['time']}s)"
            ok = ok and (r == bool(sol))
        if 'apta' in mode:
            r1, i1 = apta_sat(F, k-1)
            r2, i2 = apta_sat(F, k)
            line += f" apta_nodes={i1['n']} treeclique={i1['clique']} APTA@k-1={r1} APTA@k={r2}({i2.get("time","clique>k")})"
            ok = ok and (r1 is False) and (r2 == bool(sol))
            if 'k1' in mode and not sol:
                r3, i3 = apta_sat(F, k+1); line += f" APTA@k+1={r3}"
        if 'free' in mode:
            r2, i2 = apta_sat(F, k, clique=False)
            line += f" APTAnoSB@k={r2}({i2.get('time')}s)"
            ok = ok and (r2 == bool(sol))
        line += ' OK' if ok else ' FAIL'
        print(line, flush=True)
        res[ok] = res.get(ok, 0) + 1
    print('summary', res)

if __name__ == '__main__':
    l, T, nR, N, seed = map(int, sys.argv[1:6]); mode = sys.argv[6]
    run(l, T, nR, N, seed, mode)
