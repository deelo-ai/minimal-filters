import itertools, sys, time
from msep import *; from distf import dist_chif
L = int(sys.argv[1]); idx = int(sys.argv[2]); k = 3
c = []
for labs in itertools.product([None, True, False], repeat=L+1):
    A = {(0,)*j: b for j, b in enumerate(labs) if b is not None}
    if True not in labs or False not in labs or max(len(w) for w in A) != L: continue
    s, _ = minsep(plain(A), [0], [0])
    if s == 3 and dist_chif(A) < 2.5: c.append(A)
print(len(c), 'candidates', [sorted((len(w), b) for w, b in A.items()) for A in c], flush=True)
A = c[idx]
t = time.time(); P = freepow(A, k, 1); print('nodes', len(P), flush=True)
ok, d = solve(P, 26, [0,1,2], [0,1,2])
if ok: assert check(P, d)
print(sorted((len(w), b) for w, b in A.items()), 'sep 3 chi_f 2, k=3, 26 states', 'SAT-COUNTEREXAMPLE' if ok else 'UNSAT', '%.0fs' % (time.time()-t), flush=True)
