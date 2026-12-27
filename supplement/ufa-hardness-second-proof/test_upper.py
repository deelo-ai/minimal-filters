import sys, random, itertools
from filt import *
from upper import *
from pipeline import binarise
from sat import cover_sat, greedy_clique
m, n1, N, seed, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(seed); T = 2**(n1+1) - 1; Pmax = (3**(m+1) - 1)//2
allpat = [''.join(p) for p in itertools.product('01*', repeat=m)]
cnt = {}
fams = [sorted(c) for r in range(1, len(allpat)+1) for c in __import__('itertools').combinations(allpat, r)] if 'all' in mode else None
for it in range(N if fams is None else len(fams)):
    fam = sorted(set(rng.sample(allpat, rng.randint(1, min(len(allpat), 6))))) if fams is None else fams[it]
    h = hit_number(fam, m)
    D = trie_dfa(fam, m)
    F, spine = build_FN(D, m, n1)
    rs, _ = reached(F); sets = list(rs)
    sso = is_sso(F, sets); li = local_inj(F, sets)
    a1 = ambiguous(F, {'o1'})[0]; a0 = ambiguous(F, {'o0'})[0]
    spn = spine_exact(F, sets, frozenset(spine))
    # NFA version: union of two overlapping trie DFAs (fam and a random superset/overlap) -> expect ambiguity
    fam2 = sorted(set(fam[:1] + rng.sample(allpat, 2)))
    NN = union_nfa([fam, fam2], m); FN2, _ = build_FN(NN, m, n1)
    a1n = ambiguous(FN2, {'o1'})[0] or ambiguous(FN2, {'o0'})[0]
    line = f"m={m} n'={n1} T={T} Pmax={Pmax} fam={fam} h={h} |V|={len(F['col'])} sso={sso} locinj_viol={len(li)} spine_viol={len(spn)} A1amb={a1} A0amb={a0} | NFA-union version ambiguous={a1n}"
    ok = sso and not li and not a1 and not a0 and not spn
    # binary pipeline: C(ii) + spine-Bin'
    G = cii(F, {'o1'}, {'o0'}); PG = spine | {'O1', 'O0'}
    rsG, _ = reached(G); setsG = list(rsG)
    okG = is_sso(G, setsG) and not local_inj(G, setsG) and not spine_exact(G, setsG, frozenset(PG))
    if 'bin' in mode:
        B, _, mm = binarise(G); Bp, PB, _ = binarise(G, spine=PG)
        c4 = joint_spec_equal(B, Bp)[0]
        rsB, _ = reached(Bp); setsB = list(rsB)
        c5 = is_sso(Bp, setsB) and not local_inj(Bp, setsB) and not spine_exact(Bp, setsB, frozenset(PB))
        A0 = {v for v in PB if Bp['col'][v] == 0}; A1 = {v for v in PB if Bp['col'][v] == 1}
        c6 = not ambiguous(Bp, A0)[0] and not ambiguous(Bp, A1)[0] and not ambiguous(Bp, PB)[0]
        line += f" | G ok={okG} Bin'|V|={len(Bp['col'])} spec(Bin)=spec(Bin')={c4} Bin' sso/locinj/spine={c5} A0,A1 unamb={c6}"
        ok = ok and okG and c4 and c5 and c6
    if 'min' in mode:
        cl = greedy_clique(G, setsG)
        lo, hi = h*T + 2, h*T + Pmax + 3   # min(G) = min_sep + 1
        r_lo, _ = cover_sat(G, lo - 1, sb_strings=cl, reached_sets=setsG) if len(cl) <= lo - 1 else (False, None)
        # find exact min by increasing k from lo
        k = lo; mn = None
        while k <= hi:
            r, info = cover_sat(G, k, sb_strings=cl, reached_sets=setsG) if len(cl) <= k else (False, None)
            if r: mn = k; break
            k += 1
        line += f" | clique={len(cl)} min(G)={mn} min_sep={mn-1 if mn else None} in [hT+1,hT+Pmax+2]=[{h*T+1},{h*T+Pmax+2}]: {mn is not None and h*T+1 <= mn-1 <= h*T+Pmax+2} (UNSAT at hT+1: {not r_lo})"
        ok = ok and mn is not None and not r_lo
    print(line, 'OK' if ok else 'FAIL', flush=True); cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt)
