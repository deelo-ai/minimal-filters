"""Theorem 7 pipeline: 3-CNF -> k=2 sample tree -> compression -> merge initial vertices -> padding."""
import random, sys, time
from pfdm import *
from constructions import *
from tests import sat3, rand_cnf, max_appear

def merge(F):
    V = ['IOTA'] + F['V']
    tr = {k: set(s) for k, s in F['tr'].items()}
    for y in F['Y']:
        T = set()
        for v in F['V0']:
            T |= F['tr'].get((v, y), set())
        if T: tr[('IOTA', y)] = T
    col = dict(F['col']); col['IOTA'] = set(colours(F, F['V0']))
    return mk(V, {'IOTA'}, F['Y'], tr, col)

rng = random.Random(int(sys.argv[1])); cnt = [0, 0]; t0 = time.time()
for t in range(int(sys.argv[2])):
    nv = rng.randint(1, 3); m = rng.randint(1, 4 * nv)
    cls = rand_cnf(rng, nv, m)
    pos, neg = k2_sample(nv, cls)
    F = sample_tree(pos, neg)
    Ft, code = auto_compress(F, max_appear(F))
    G = pad(merge(Ft))
    assert len(G['V0']) == 1
    s = sat3(nv, cls)
    assert sim_exists_sat(G, 3) == s and not sim_exists_sat(G, 2), (nv, cls)
    cnt[s] += 1
print('pipeline (compress+merge+pad, k=3): %d agree (unsat %d, sat %d) %.1fs' % (sum(cnt), cnt[0], cnt[1], time.time() - t0))
