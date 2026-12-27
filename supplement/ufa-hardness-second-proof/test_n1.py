import sys, random
from n1fam import *
from tiling import tiling_solve, rand_tiling
from upper import trie_dfa, build_FN, cii
from filt import *
from pipeline import binarise
seed, N, n, dmax, n1, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
rng = random.Random(seed); cnt = {}
for it in range(N):
    d = rng.randint(1, dmax); Rh, Rv, t0 = rand_tiling(d, rng.choice([0.5, 0.7, 0.9]), rng)
    til = bool(tiling_solve(d, Rh, Rv, t0, n))
    fam, m, K = family(d, Rh, Rv, t0, n)
    line = f"n={n} d={d} m={m} |fam|={len(fam)} K={K} tiling={til}"
    ok = True
    if 'h' in mode:
        cl = disjoint_clique(fam); hK = hit_le(fam, m, K, pin=cl); hK1 = hit_le(fam, m, K-1, pin=cl)
        line += f" disjoint-clique={len(cl)} h<=K:{hK} h<=K-1:{hK1}"
        ok = ok and hK == til and not hK1
    if 'u' in mode:
        D = trie_dfa(fam, m); F, spine = build_FN(D, m, n1)
        rs, _ = reached(F); sets = list(rs)
        li = local_inj(F, sets); sso = is_sso(F, sets)
        a1 = ambiguous(F, {'o1'})[0]; a0 = ambiguous(F, {'o0'})[0]
        line += f" | F_N(trie DFA, n'={n1}) |V|={len(F['col'])} cells={len(sets)} sso={sso} locinj_viol={len(li)} A1amb={a1} A0amb={a0}"
        ok = ok and sso and not li and not a1 and not a0
        if 'b' in mode:
            G = cii(F, {'o1'}, {'o0'}); PG = spine | {'O1', 'O0'}
            Bp, PB, mm = binarise(G, spine=PG)
            rsB, _ = reached(Bp); setsB = list(rsB)
            A0 = {v for v in PB if Bp['col'][v] == 0}; A1 = {v for v in PB if Bp['col'][v] == 1}
            c = is_sso(Bp, setsB) and not local_inj(Bp, setsB) and not spine_exact(Bp, setsB, frozenset(PB)) and not ambiguous(Bp, A0)[0] and not ambiguous(Bp, A1)[0]
            line += f" | Bin'(C(ii)) |V|={len(Bp['col'])} cells={len(setsB)} ok={c}"
            ok = ok and c
    print(line, 'OK' if ok else 'FAIL', flush=True); cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt)
