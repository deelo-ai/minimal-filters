# exhaustive search of unary samples: sep(free D_2 A) vs sep(A)^2
import itertools, sys
from msep import *
L = int(sys.argv[1]); res = {}
for labs in itertools.product([None, True, False], repeat=L+1):
    A = {(0,)*j: b for j, b in enumerate(labs) if b is not None}
    if True not in labs or False not in labs: continue
    if max(len(w) for w in A) != L: continue
    s, _ = minsep(plain(A), [0], [0])
    if s < 3: res[(s,)] = res.get((s,), 0)+1; continue
    P = freepow(A, 2, 1)
    ok, d = solve(P, s*s-1, [0, 1], [0, 1]); s2 = s*s-1 if ok else s*s
    key = (s, s2); res[key] = res.get(key, 0)+1
    if s2 < s*s: print('COUNTEREXAMPLE', A, s, s2, flush=True)
print('L', L, res, flush=True)
