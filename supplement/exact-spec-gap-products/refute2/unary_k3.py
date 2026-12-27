import itertools, sys, time
from msep import *
L = int(sys.argv[1]); k = 3
for labs in itertools.product([None, True, False], repeat=L+1):
    A = {(0,)*j: b for j, b in enumerate(labs) if b is not None}
    if True not in labs or False not in labs or max(len(w) for w in A) != L: continue
    s, _ = minsep(plain(A), [0], [0])
    if s < 3: continue
    t = time.time(); P = freepow(A, k, 1)
    ok, d = solve(P, s**k-1, [0,1,2], [0,1,2])
    if ok: assert check(P, d)
    print(A, 'sep', s, 'k=3 nodes', len(P), s**k-1, 'states', 'SAT-COUNTEREXAMPLE' if ok else 'UNSAT', '%.0fs' % (time.time()-t), flush=True)
