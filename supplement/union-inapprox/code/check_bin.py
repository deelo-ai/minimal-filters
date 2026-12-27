"""Check pfdm Thm B (m(Bin(G)) = (|Y|+1) m(G) + 1) on lean power filters G[P,k] (|Y|=3).
Bin(G) built from the text of Construction con:bin.  usage: python3 check_bin.py"""
import sys, time
from flib import *
from leanpow import *
from gap_scaling import slot_pres


def binarize(G, g0, g1):
    Y = G['Y']; m = len(Y) + 1
    V, col, T = [], {}, {}
    def tr(a, y, b): T.setdefault((a, y), set()).add(b)
    for v in G['V']:
        for io in (0, 1):
            for j in range(m):
                V.append((v, io, j)); col[(v, io, j)] = G['col'][v] if j == 0 else frozenset([g0])
    V += ['X', "X'"]; col['X'] = col["X'"] = frozenset([g1])
    V0 = {(v, 0, 0) for v in G['V0']}
    for v in G['V']:
        for io in (0, 1):
            for j in range(m - 1):
                tr((v, io, j), 'a', (v, io, j + 1))
            tr((v, io, m - 1), 'a', 'X')
            for j in range(m - 1):
                for w in G['T'].get((v, Y[j]), ()):
                    tr((v, io, j), 'b', (w, 0, 0))
        tr((v, 0, m - 1), 'b', (v, 1, 0))
    tr('X', 'a', "X'")
    return dict(V=V, V0=V0, Y=['a', 'b'], T=T, col=col)


def exact_min_clique(F, budget=300):
    D = determinize(F)
    K = greedy_clique(len(D[0]), incompat_pairs(D, F['Y']))
    for N in range(len(K), 10 ** 6):
        r = sat_min_le(D, F['Y'], N, clique=K, budget=budget)
        if r is None:
            return None, len(D[0]), len(K)
        if r:
            return N, len(D[0]), len(K)


yes = slot_pres(1, [('0', '1')], 1)
no = slot_pres(2, [('00', '01'), ('01', '10'), ('00', '10')], 2)
for name, (nfas, U, X, A, r), l, L, ks in [('YES', yes, 1, 1, [1, 2, 3]), ('NO', no, 2, 2, [1])]:
    for k in ks:
        G = build_G(nfas, l, L, k)
        mG, dG, _ = exact_min_clique(G)
        B = binarize(G, 'e', 'a0')
        t0 = time.time()
        mB, dB, kB = exact_min_clique(B)
        ok = (mB == 4 * mG + 1)
        print('%s k=%d m(G)=%s |D(G)|=%d m(Bin G)=%s |D(Bin)|=%d clique=%d 4m+1=%d %s (%.1fs)'
              % (name, k, mG, dG, mB, dB, kB, 4 * mG + 1, 'OK' if ok else 'MISMATCH/timeout', time.time() - t0), flush=True)
