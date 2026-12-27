"""Independent (our solver) check of refuter-2's informative Conjecture-M cases:
for informative A (sep(A)>=3, chi_f(Dist A)<sep(A)) test whether free D_2(A) has a separator with sep(A)^2-1 states.
usage: verify_inf.py bin2|unary L  idx_start idx_step"""
import sys, itertools, time
sys.path.insert(0, '../code')
from sep import min_sep, dist_graph, chi_frac, disj_product_free, sat_sep, apta, distinguishable_pairs, greedy_clique
fam = sys.argv[1]; L = int(sys.argv[2]); st, step = int(sys.argv[3]), int(sys.argv[4])
cands = []
if fam == 'bin2':
    words = [w for l in range(L + 1) for w in itertools.product(range(2), repeat=l)]; seen = set()
    for labs in itertools.product([None, True, False], repeat=len(words)):
        if True not in labs or False not in labs: continue
        A = {w: b for w, b in zip(words, labs) if b is not None}
        c = min(tuple(sorted((tuple(a ^ sw for a in w), b ^ ls) for w, b in A.items())) for sw in (0, 1) for ls in (0, 1))
        if c in seen: continue
        seen.add(c); cands.append(A)
else:
    for labs in itertools.product([None, True, False], repeat=L + 1):
        if True not in labs or False not in labs: continue
        A = {(0,) * j: b for j, b in enumerate(labs) if b is not None}
        if max(len(w) for w in A) == L: cands.append(A)
j = 0
for A in cands:
    s = min_sep(A)
    if s < 3: continue
    o, V, E = dist_graph(A); cf = chi_frac(V, E)
    if abs(cf - s) < 1e-6: continue
    j += 1
    if (j - 1) % step != st: continue
    sig = 2 if fam == 'bin2' else 1
    P = disj_product_free(A, 2, sigma=sig)
    order, ch, lab = apta(P); cl = greedy_clique(order, ch, lab, distinguishable_pairs(order, ch, lab))
    t = time.time(); ok, _ = sat_sep(P, s * s - 1, alphabet=list(range(2 * sig + 2)), clique=cl)
    print('inf#%d' % j, {''.join(map(str, w)) or 'e': '+' if b else '-' for w, b in A.items()}, 'sep', s, 'chi_f %.2f' % cf,
          '|P|', len(P), 'clique', len(cl), 'sat(%d)=' % (s * s - 1), ok, '%.1fs' % (time.time() - t), flush=True)
print('done', fam, L, st, step, flush=True)
