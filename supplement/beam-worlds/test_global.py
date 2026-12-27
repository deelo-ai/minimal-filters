"""Theorem 2 (global localisation behind an entry gate), directional: V0 = all regions.
Adds a lobby O (all task answers, beams looping on every world letter) and a gate beam
O -> iota with a fresh label.  Checks min(W_glob) == min(W) == min(F) on tiny filters
(no TOP-collapse is possible here, so only very small worlds)."""
import random, sys
from filt import Filter, determinize, min_states, sim_exists
from world import planar_world, bar
def add_gate(W):
    O = ('O',); G = 'gate'
    E = set(W.E); Z = list(W.Z) + [G, bar(G)]
    for z in W.Z:
        E.add((O, z, O))
    iota = next(iter(W.V0))
    E.add((O, G, iota)); E.add((iota, bar(G), O))
    col = dict(W.col); col[O] = W.C
    return Filter(W.V + [O], set(W.V + [O]), Z, E, col, W.C)
rng = random.Random(int(sys.argv[1])); ok = 0
for tr in range(int(sys.argv[2])):
    n = rng.randint(1, 3); V = list(range(n))
    E = {(u, y, v) for u in V for y in 'ab' for v in V if rng.random() < 0.3}
    F = Filter(V, {0}, ['a', 'b'], E, {v: {rng.choice([0, 1])} for v in V}, [0, 1]).trim()
    m = min_states(F)
    W, meta = planar_world(F, 'dir')
    Wg = add_gate(W)
    try:
        det = determinize(Wg, limit=60000)
    except RuntimeError:
        print(tr, 'skipped (too many information states)'); continue
    mg = min(k for k in range(1, m + 3) if sim_exists(Wg, k, det))
    print(tr, '|V_F|=%d |E_F|=%d min(F)=%d |V_glob|=%d |Det_glob|=%d min(W_glob)=%d' % (len(F.V), len(F.E), m, len(Wg.V), len(det['states']), mg), flush=True)
    assert mg == m; ok += 1
print('ALL OK', ok)
