import sys, time
from msep import *
n = 5; E = [(i, (i+1) % n) for i in range(n)]
# alphabet: vertices 0..4, edges 5..9 ; word (u, e) positive if u = min endpoint, negative if max
A = {}
for j, (u, w) in enumerate(E):
    a, b = min(u, w), max(u, w)
    A[(a, 5+j)] = True; A[(b, 5+j)] = False
s, _ = minsep(plain(A), list(range(10)), [0]); print('sep(A_C5)', s, flush=True)
P = freepow(A, 2, 10); print('free D2 labelled words', len(P), flush=True)
kk = int(sys.argv[1]); t = time.time()
ok, d = solve(P, kk, list(range(20)), [0, 1])
if ok: assert check(P, d)
print('states', kk, 'SAT' if ok else 'UNSAT', '%.0fs' % (time.time()-t), flush=True)
