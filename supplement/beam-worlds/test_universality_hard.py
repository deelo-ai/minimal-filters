"""as test_universality, but only filters with min(F) >= 3 (rejection sampling), and
also the vertex-single-output variant is not needed here.  usage: SEED N"""
import random, sys, time
from filt import determinize, min_states, sim_exists
from world import planar_world
from test_universality import rand_filter, check_blocks
rng = random.Random(int(sys.argv[1])); done = 0
while done < int(sys.argv[2]):
    n = rng.randint(3, 5)
    F = rand_filter(rng, n, ['a', 'b'], [0, 1, 2], rng.choice([0.25, 0.35]))
    m = min_states(F, kmax=12)
    if m < 3:
        continue
    for mode in ('dir', 'undir'):
        W, meta = planar_world(F, mode); check_blocks(meta['F1'], W, meta, rng)
        det = determinize(W)
        hi = sim_exists(W, m, det); lo = not sim_exists(W, m - 1, det)
        print(done, mode, '|V|=%d |E|=%d min(F)=%d |Det_W|=%d T=%d crossings=%d SAT@min=%s UNSAT@min-1=%s'
              % (len(F.V), len(F.E), m, len(det['states']), meta['T'], len(meta['drawing']['crossings']), hi, lo), flush=True)
        assert hi and lo
    done += 1
print('ALL OK', done)
