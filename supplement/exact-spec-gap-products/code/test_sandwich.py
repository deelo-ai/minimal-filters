"""Check  chi_f(Dist A)^k <= chi(Dist A)^... ; sep(A) <= sep(D_k A) <= max(2,sep(A)^k)  and record
sep(D_k A) vs sep(A)^k on random samples (free-interleaving finite disjunctive power).
usage: test_sandwich.py SEED N L k"""
import sys, random, time
from collections import Counter
from sep import *
seed, N, L, k = map(int, sys.argv[1:5])
rng = random.Random(seed)
bad = 0; rows = []; t0 = time.time()
for t in range(N):
    A = random_sample(rng, alph=2, maxlen=L, npos=rng.randint(1, 3), nneg=rng.randint(1, 3), fixed_len=False)
    s = min_sep(A)
    order, V, E = dist_graph(A)
    cf = chi_frac(V, E); ch = chi_sat(V, E)
    P = disj_product_free(A, k)
    sk = min_sep(P)
    ok = (cf ** k <= sk + 1e-9) and (s <= sk) and (sk <= max(2, s ** k)) and (ch <= s) and (cf <= ch + 1e-9)
    if not ok: bad += 1; print('VIOLATION', A, s, ch, cf, sk, flush=True)
    rows.append((s, ch, round(cf, 3), sk))
    print('row', t, 'sep', s, 'chi', ch, 'chif %.3f' % cf, 'sepDk', sk, '|Dk|', len(P), '%.1fs' % (time.time() - t0), flush=True)
print('sandwich seed', seed, 'N', N, 'L', L, 'k', k, 'violations', bad)
print('counts (sep, chi, chi_f, sep_Dk):', sorted(Counter(rows).items()))
