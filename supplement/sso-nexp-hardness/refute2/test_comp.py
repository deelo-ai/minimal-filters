"""Test Lemma 7.1 (min(F^2)=min(F)+1) and Lemma 7.2 (Bin preserves SSO, min formula) on random small SSO filters, exact min by unassisted SAT."""
import random, sys
from core import *

def rand_sso(rnd, n, Y, C, p):
    while True:
        F = Fil()
        for v in range(n): F.v(v, rnd.choice(C))
        F.V0 = {0} if rnd.random() < .6 else {0, 1}
        for v in range(n):
            for y in Y:
                for w in range(n):
                    if rnd.random() < p: F.e(v, y, w)
        if F.Y() and F.sso() and len(F.infos()) > 2: return F

def compress(F):
    G = Fil(); C = sorted(set(F.col.values()), key=str)
    for v in F.col: G.v(('o', v), 0)
    G.v('ONE', 1); G.v('ZERO', 0); G.V0 = {('o', v) for v in F.V0}
    for (v, y), ws in F.tr.items():
        for w in ws: G.e(('o', v), y, ('o', w))
    for v in F.col:
        for c in C: G.e(('o', v), ('!', c), 'ONE' if F.col[v] == c else 'ZERO')
    return G

def Bin(G, g0, g1):
    Y = G.Y(); m = len(Y) + 1; B = Fil()
    for v in G.col:
        for io in (0, 1):
            for j in range(m): B.v((v, io, j), G.col[v] if j == 0 else g0)
    B.v('X', g1); B.v("X'", g1); B.V0 = {(v, 0, 0) for v in G.V0}
    for v in G.col:
        for io in (0, 1):
            for j in range(m - 1): B.e((v, io, j), 'a', (v, io, j + 1))
            B.e((v, io, m - 1), 'a', 'X')
            for j in range(m - 1):
                for w in G.tr.get((v, Y[j]), set()): B.e((v, io, j), 'b', (w, 0, 0))
        B.e((v, 0, m - 1), 'b', (v, 1, 0))
    B.e('X', 'a', "X'")
    return B

import builtins
if __name__ == "__main__":
  pass
mode = sys.argv[1]; N = int(sys.argv[2])
rnd = random.Random(int(sys.argv[3]))
bad = 0
for it in range(N):
    if mode == 'comp':
        F = rand_sso(rnd, rnd.randint(3, 6), ['x', 'y', 'z'][:rnd.randint(1, 3)], ['A', 'B', 'C'][:rnd.randint(2, 3)], 0.25)
        m1 = min_exact(F); F2 = compress(F); assert F2.sso(); m2 = min_exact(F2)
        ok = (m2 == m1 + 1)
    else:
        F = rand_sso(rnd, rnd.randint(3, 5), ['x', 'y'][:rnd.randint(1, 2)], [0, 1], 0.25)
        m1 = min_exact(F); B = Bin(F, 0, 1); s = B.sso(); m2 = min_exact(B, lo=1, hi=40)
        ok = s and (m2 == (len(F.Y()) + 1) * m1 + 1)
    print(it, len(F.col), m1, m2, ok, flush=True)
    bad += not ok
print('bad', bad)
