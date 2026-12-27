"""vertex-single-output variant (one task answer per region) : min(world) == min(F)"""
import random, sys
from filt import Filter, determinize, min_states, sim_exists
from world import planar_world
rng = random.Random(int(sys.argv[1])); ok = 0
for tr in range(int(sys.argv[2])):
    n = rng.randint(2, 5); V = list(range(n))
    E = {(u, y, v) for u in V for y in 'ab' for v in V if rng.random() < 0.3}
    col = {v: {rng.choice([0, 1, 2])} for v in V}
    F = Filter(V, {0}, ['a', 'b'], E, col, [0, 1, 2]).trim()
    m = min_states(F, kmax=10)
    for mode in ('dir', 'undir'):
        W, meta = planar_world(F, mode, single_output=True)
        assert all(len(c) == 1 for c in W.col.values())
        det = determinize(W)
        assert sim_exists(W, m, det) and (m == 1 or not sim_exists(W, m - 1, det)), 'MISMATCH'
        ok += 1
    print(tr, 'min=%d |V_W|=%d |Det_W|=%d ok' % (m, len(W.V), len(det['states'])), flush=True)
print('ALL OK', ok)
