"""ablations: remove one gadget and see whether min(world) still equals min(F)"""
import random, sys
from filt import determinize, min_states, sim_exists
from world import planar_world
from test_universality import rand_filter
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
cnt = {}
for tr in range(trials):
    F = rand_filter(rng, rng.randint(2, 4), ['a', 'b'], [0, 1, 2], rng.choice([0.2, 0.3, 0.4]))
    m = min_states(F, kmax=12)
    for mode in ('dir', 'undir'):
        for name, kw in [('noshadow', dict(shadows=False)), ('nocloset', dict(closets=False)),
                         ('noseparation', dict(separate=False))]:
            W, meta = planar_world(F, mode, **kw)
            try:
                det = determinize(W, limit=200000)
            except RuntimeError:
                cnt[(mode, name, 'blowup')] = cnt.get((mode, name, 'blowup'), 0) + 1; continue
            mw = min_states(W, kmax=m + 6, det=det)
            key = (mode, name, 'equal' if mw == m else ('larger' if (mw is None or mw > m) else 'smaller'))
            cnt[key] = cnt.get(key, 0) + 1
            print(tr, mode, name, 'min(F)=%d min(W)=%s' % (m, mw), flush=True)
for k in sorted(cnt): print(k, cnt[k])
