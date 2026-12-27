import itertools, sys
from msep import *; from distf import dist_chif
for L in (3, 4, 5):
    cnt = {}
    for labs in itertools.product([None, True, False], repeat=L+1):
        A = {(0,)*j: b for j, b in enumerate(labs) if b is not None}
        if True not in labs or False not in labs or max(len(w) for w in A) != L: continue
        s, _ = minsep(plain(A), [0], [0])
        if s < 3: continue
        cf = dist_chif(A); key = (s, round(cf, 3)); cnt[key] = cnt.get(key, 0)+1
    print('unary L', L, '(sep, chi_f(Dist)) counts', cnt, flush=True)
