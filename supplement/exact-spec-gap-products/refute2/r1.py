import itertools
from msep import *
def gs(n):
    A = {}
    for j in range(n):
        u, w = j, (j+1) % n
        A[(min(u,w), n+j)] = True; A[(max(u,w), n+j)] = False
    return A
def inter(u, v):
    if not u: yield v; return
    if not v: yield u; return
    for r in inter(u[1:], v): yield (u[0],)+r
    for r in inter(u, v[1:]): yield (v[0],)+r
for n in (3, 5):
    A = gs(n); sig = 2*n
    for op in ('xor', 'and'):
        P = {}
        for u, a in A.items():
            for v, b in A.items():
                vv = tuple(c+sig for c in v)
                lab = (a != b) if op == 'xor' else (a and b)
                for w in inter(u, vv): P[w] = lab
        s, _ = minsep(plain(P), list(range(2*sig)), [0])
        print('C%d shuffle-%s sep(A)=%d sep(prod)=%d' % (n, op, minsep(plain(A), list(range(sig)), [0])[0], s), flush=True)
