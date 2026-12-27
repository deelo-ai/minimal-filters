"""Classify the exhaustive Conjecture-M test families (refuter-2's bin2 L<=2 and unary L<=4)
into instances where sep(D_2 A)=sep(A)^2 is FORCED by Theorem P (sep(A)<=2, or chi_f(Dist A)=sep(A))
and INFORMATIVE ones (sep>=3 and chi_f<sep). Uses our own sep.py (min_sep, dist_graph, chi_frac).
usage: classify.py bin2 | unary L"""
import sys, itertools
sys.path.insert(0, '../code')
from sep import min_sep, dist_graph, chi_frac
fam = sys.argv[1]
res = {}; inf = []
def handle(A):
    s = min_sep(A)
    if s < 3: res[('sep<=2',)] = res.get(('sep<=2',), 0) + 1; return
    order, V, E = dist_graph(A); cf = round(chi_frac(V, E), 4)
    key = (s, cf, 'forced' if abs(cf - s) < 1e-6 else 'informative')
    res[key] = res.get(key, 0) + 1
    if key[2] == 'informative': inf.append((A, s, cf))
if fam == 'bin2':
    L = 2
    words = [w for l in range(L + 1) for w in itertools.product(range(2), repeat=l)]
    seen = set()
    for labs in itertools.product([None, True, False], repeat=len(words)):
        if True not in labs or False not in labs: continue
        A = {w: b for w, b in zip(words, labs) if b is not None}
        c = min(tuple(sorted((tuple(a ^ sw for a in w), b ^ ls) for w, b in A.items())) for sw in (0, 1) for ls in (0, 1))
        if c in seen: continue
        seen.add(c); handle(A)
else:
    L = int(sys.argv[2])
    for labs in itertools.product([None, True, False], repeat=L + 1):
        if True not in labs or False not in labs: continue
        A = {(0,) * j: b for j, b in enumerate(labs) if b is not None}
        if max(len(w) for w in A) != L: continue
        handle(A)
print(fam, sys.argv[2:] , 'distinct', sum(res.values()), dict(sorted(res.items(), key=str)), flush=True)
for A, s, cf in inf[:5]: print('  example informative', {''.join(map(str, w)) or 'e': ('+' if b else '-') for w, b in A.items()}, 'sep', s, 'chi_f', cf)
