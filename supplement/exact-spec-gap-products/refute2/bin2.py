# exhaustive over binary samples with words of length <= L (L=2), up to symmetry-ish; free D_2 check
import itertools, sys
from msep import *
L = int(sys.argv[1]); part, nparts = int(sys.argv[2]), int(sys.argv[3])
words = [w for l in range(L+1) for w in itertools.product(range(2), repeat=l)]
res = {}; seen = set(); cnt = 0
for labs in itertools.product([None, True, False], repeat=len(words)):
    if True not in labs or False not in labs: continue
    cnt += 1
    if cnt % nparts != part: continue
    A = {w: b for w, b in zip(words, labs) if b is not None}
    # canonical under letter swap and label swap
    def canon(B):
        f = []
        for sw in (0, 1):
            for ls in (0, 1):
                f.append(tuple(sorted((tuple(a ^ sw for a in w), b ^ ls) for w, b in B.items())))
        return min(f)
    c = canon(A)
    if c in seen: continue
    seen.add(c)
    s, _ = minsep(plain(A), [0, 1], [0])
    if s < 3: res[(s,)] = res.get((s,), 0)+1; continue
    P = freepow(A, 2, 2)
    ok, d = solve(P, s*s-1, [0,1,2,3], [0,1])
    if ok:
        assert check(P, d); print('COUNTEREXAMPLE', A, s, '<=', s*s-1, flush=True)
        key = (s, 'lt')
    else: key = (s, 'eq')
    res[key] = res.get(key, 0)+1
print('L', L, 'part', part, res, flush=True)
