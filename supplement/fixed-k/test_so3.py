import random, sys, time
from pfdm import *
from constructions import *
from tests import sat3, rand_cnf
rng = random.Random(int(sys.argv[1]))
cnt = [0, 0]; t0 = time.time()
for t in range(int(sys.argv[2])):
    nv = rng.randint(1, 4); m = rng.randint(1, 5 * nv)
    cls = rand_cnf(rng, nv, m)
    F = so3_tree(nv, cls)
    assert all(len(F['col'][v]) == 1 for v in F['V'])
    s = sat3(nv, cls)
    assert sim_exists_sat(F, 3) == s, (nv, cls)
    assert not sim_exists_sat(F, 2)
    if nv <= 1 and len(cls) <= 3: assert sim_exists_backtrack(F, 3) == s
    cnt[s] += 1
print('single-output deterministic trees, k=3: %d agree (unsat %d, sat %d) %.1fs' % (sum(cnt), cnt[0], cnt[1], time.time()-t0))
