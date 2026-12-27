"""Theorem C evidence. usage: python3 test_fk.py SEED TRIALS
For random graphs: min(F)=1 iff not 3-colourable for the ternary gadget (cyclic and acyclic) and
for its binary encoding; after p = 1, 2 paddings on the existing letter '0':
min <= 1+p iff not 3-colourable and min > p always (SAT decider and enumeration decider)."""
import sys, random
from fk import fk_ternary, binarize, pad_letter, three_colourable, min_is_one
import pfdm
from enum_alg import sim_exists_enum

seed, trials = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
bad = 0; cnt = {True: 0, False: 0}; sizes = []
for t in range(trials):
    n = rng.randint(2, 7)
    pe = rng.choice([0.3, 0.5, 0.7, 0.9])
    edges = [(i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1) if rng.random() < pe]
    col3 = three_colourable(n, edges)
    cnt[col3] += 1
    want1 = not col3
    for acyc in (False, True):
        F = fk_ternary(n, edges, acyc)
        Fb, L, _ = binarize(F)
        sizes.append((n, len(F['V']), len(Fb['V'])))
        r = [min_is_one(F), min_is_one(Fb), pfdm.sim_exists_sat(F, 1), pfdm.sim_exists_sat(Fb, 1)]
        if any(x != want1 for x in r):
            bad += 1; print('BAD k=1', n, edges, acyc, r)
        G = Fb
        for p in (1, 2):
            G = pad_letter(G, '0', '#%d' % p, ('iota', p))
            k = 1 + p
            a = pfdm.sim_exists_sat(G, k)
            b = pfdm.sim_exists_sat(G, k - 1)
            e = sim_exists_enum(G, k) if (acyc and n <= 5) else a
            if a != want1 or b or e != a:
                bad += 1; print('BAD pad', p, n, edges, acyc, a, b, e)
print('trials', trials, '3-colourable', cnt[True], 'not', cnt[False], 'bad', bad)
print('max |V| ratio binary/ternary-n:', max(s[2] / s[0] for s in sizes), 'example sizes (n,|V|,|Vbin|):', sizes[:6])
