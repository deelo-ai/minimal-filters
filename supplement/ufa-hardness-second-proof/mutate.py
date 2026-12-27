"""Test power: mutate the construction and check that the SAT-vs-HCT agreement breaks."""
import random, sys
from filt import *; from build_F import *; from sat import cover_sat
rng = random.Random(77); res = {'noD4': [0, 0], 'noKappa': [0, 0], 'noJunk_k-(T-1)(2^(l+1)-1)': [0, 0]}
for it in range(60):
    l, T = 2, 2
    A, Forb, Bad = rand_hct(l, T, 3, rng.choice([0.05, 0.1, 0.2]), rng.choice([0, 0.3]), rng)
    sol = bool(hct_solve(l, T, A, Forb, Bad))
    for mut in res:
        F, k, P = build_F(l, T, A, Forb, Bad)
        if mut == 'noD4':
            for v in list(F['tr']):
                if v[0] == 'tag':
                    for y in list(F['tr'][v]):
                        if y[0] == 'zeta': F['tr'][v][y].discard(('S', 'X0'))
        if mut == 'noKappa':
            for v in list(F['tr']):
                if v[0] == 'tau': F['tr'][v].pop('kap', None)
        if mut.startswith('noJunk'):
            for v in list(F['tr']):
                if v == ('t', 0):
                    for y in list(F['tr'][v]):
                        if y[0] == 'J': F['tr'][v].pop(y)
            k = k - (T-1)*(2**(l+1)-1)
        rs, _ = reached(F); sets = list(rs)
        Ks = [s for s in K_strings(l, T) if not (mut.startswith('noJunk') and s and s[0][0] == 'J')]
        KS = []
        for st in Ks:
            S = frozenset(F['V0'])
            for y in st: S = post(F, S, y)
            KS.append(S)
        isb = bad_pairs(F)
        assert len(KS) == k and all(sets_conflict(isb, KS[i], KS[j]) for i in range(k) for j in range(i+1, k))
        r, _ = cover_sat(F, k, sb_strings=KS, reached_sets=sets)
        res[mut][0] += 1; res[mut][1] += (r != sol)
print('mutation -> (#instances, #disagreements with HCT):', res)
