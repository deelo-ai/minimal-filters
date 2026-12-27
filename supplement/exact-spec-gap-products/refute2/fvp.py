import sys, time
from msep import *
S = [{(1, 1, 0): True, (0, 0, 1): True, (0, 1, 0): False},
     {(1, 1, 1): True, (0, 1, 1): True, (1, 1, 0): True, (1, 0, 0): False, (1, 0, 1): False},
     {(1, 1, 1): True, (0, 1, 0): True, (0, 1, 1): True, (0, 0, 1): True, (1, 0, 0): False, (0, 0, 0): False},
     {(0, 1, 1): True, (1, 1, 0): True, (1, 1, 1): True, (1, 0, 1): True, (0, 0, 0): False, (0, 0, 1): False}]
A = S[int(sys.argv[1])]
s, _ = minsep(plain(A), [0, 1], [0])
P = freepow(A, 2, 2)
t = time.time()
ok, d = solve(P, s*s-1, [0,1,2,3], [0,1])
if ok: assert check(P, d)
print('sample', sys.argv[1], 'sep(A)', s, 'free D2 nodes', len(P), 'states', s*s-1, 'SAT' if ok else 'UNSAT', '%.1fs' % (time.time()-t), flush=True)
