import random, sys, itertools, time
from sso_red import *
from sat_sim import simulate_sat
from tiling_to_hct import tiling_to_hct, brute_tiling

def compress(F):
    """SSO colour compression: all old vertices colour 0, probes !_c -> one (colour 1) / zero."""
    G = Filter()
    cols = sorted(set(F.col.values()))
    for v in F.col: G.add(v, '0')
    G.add('ONE', '1'); G.add('ZERO', '0')
    G.V0 = set(F.V0)
    for (v, y), ws in F.tr.items():
        for w in ws: G.t(v, y, w)
    for v in F.col:
        for c in cols:
            G.t(v, '!' + c, 'ONE' if F.col[v] == c else 'ZERO')
    return G

rnd = random.Random(int(sys.argv[1]))
mode = sys.argv[3]
for it in range(int(sys.argv[2])):
    Th = 2; p = rnd.choice([0.5, 0.7, 0.85])
    H = {(a, b) for a in range(Th) for b in range(Th) if rnd.random() < p}
    Vr = {(a, b) for a in range(Th) for b in range(Th) if rnd.random() < p}
    t0 = rnd.randrange(Th)
    e1 = brute_tiling(1, Th, H, Vr, t0)
    l, T, A, Forb, Bad = tiling_to_hct(1, Th, H, Vr, t0)
    # restrict DFA to reachable states only (smaller filter)
    F, k, sinks = build(l, T, A, Forb, Bad)
    assert is_sso(F)[0]
    reps = clique_reps(l, T, sinks)
    t = time.time()
    if mode == 'F':
        res, _ = simulate_sat(F, k, reps)
        print('e2e', it, 'tiling', e1, '|V|', len(F.col), 'k', k, 'sat@k', res, round(time.time()-t,1), flush=True)
    else:
        G = compress(F)
        assert is_sso(G)[0]
        reps2 = reps + [('!' + F.col[('t', 0)],)]
        res, _ = simulate_sat(G, k + 1, reps2)
        print('compressed', it, 'tiling', e1, 'k+1', k + 1, 'sat', res, round(time.time()-t,1), flush=True)
    assert res == e1
