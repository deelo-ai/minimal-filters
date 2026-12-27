import sys, random, itertools
from filt import *
from upper import *
m, n1, N, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
allpat = [''.join(p) for p in itertools.product('01*', repeat=m)]; cnt = {}
for it in range(N):
    fam = sorted(set(rng.sample(allpat, rng.randint(1, min(len(allpat), 8)))))
    G, sp, F = build_FN_single(fam, m, n1)
    eq = joint_spec_equal(F, G)[0]
    rs, _ = reached(G); sets = list(rs)
    ok = eq and len(G['V0']) == 1 and is_sso(G, sets) and not local_inj(G, sets) and not spine_exact(G, sets, frozenset(sp)) \
         and not ambiguous(G, {'o1'})[0] and not ambiguous(G, {'o0'})[0]
    print(m, n1, fam, 'spec_equal', eq, 'OK' if ok else 'FAIL', flush=True); cnt[ok] = cnt.get(ok, 0) + 1
print('summary', cnt)
