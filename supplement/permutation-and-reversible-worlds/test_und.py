"""Theorem B, undirected beams.  python3 test_und.py SEED N m n"""
import sys, random, itertools
from pfdm import check_simulator
from revnexp2 import *
from test_revnexp import incompat, chromatic, run_word, annotate, structured_chi

def involutive(d2):
    for x, d in d2.items():
        for u, v in d.items():
            if d.get(v) != u: return False
    return True

seed, N, m, n = map(int, sys.argv[1:5])
rng = random.Random(seed); T = 2 ** (n + 1) - 1; bad = 0
for it in range(N):
    fam = random_family(rng, m); M = min_dfa_of(fam, m)
    W = build_world(M, n); h, Sigma = min_hitting(fam, m)
    W2 = add_parity_queries(undirected(W)); assert involutive(W2['delta'])
    Dt, Do, q0, St = build_D(W, Sigma)
    Dt2, Do2, q02, St2 = parity_product_par(Dt, Do, q0, St, W2)
    ok, npairs, wit = check_simulator(Dt2, Do2, q02, W2['V0'], W2['delta'], W2['letters'], W2['col'])
    # lower bound words in the undirected alphabet
    words = []
    for p in fam:
        for e in range(n + 1):
            for v in itertools.product('01', repeat=e):
                w = annotate(M, W['Plet'], p) + ['#'] + ['r' + c for c in v]
                words.append((p, v, [z + '^%d' % (i % 2) for i, z in enumerate(w)]))
    chi = structured_chi(W2, words, run_word, h, T)
    good = ok and chi == h * T
    bad += not good
    print('fam=%s h=%d |D_und|=%d |D_dir|=%d hT=%d D_und_ok=%s pairs=%d chi=%d %s' % (fam, h, len(St2), len(St), h*T, ok, npairs, chi, '' if good else 'BAD'), flush=True)
print('SUMMARY und seed=%d N=%d m=%d n=%d bad=%d' % (seed, N, m, n, bad))
