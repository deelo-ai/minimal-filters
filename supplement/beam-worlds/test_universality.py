"""Check  min(world(F)) == min(F)  on random filters, for both beam modes.
usage: python3 test_universality.py SEED NTRIALS
"""
import random, sys, time
from filt import Filter, determinize, min_states, sim_exists, TOP
from world import planar_world, merge_start, h_block


def rand_filter(rng, n, Y, C, p):
    V = list(range(n))
    V0 = set(rng.sample(V, rng.randint(1, min(2, n))))
    E = set()
    for u in V:
        for y in Y:
            for v in V:
                if rng.random() < p:
                    E.add((u, y, v))
    col = {}
    for v in V:
        if rng.random() < 0.8:
            col[v] = {rng.choice(C)}
        else:
            col[v] = set(rng.sample(C, 2))
    return Filter(V, V0, Y, E, col, C).trim()


def check_blocks(F1, W, meta, rng, nstr=30):
    """V_W(h(s)) == V_F1(s) for random strings s of F1, and mid-block states contain a shadow"""
    T = meta['T']; mode = meta['mode']
    for _ in range(nstr):
        S = F1.V0; SW = W.V0
        for step in range(rng.randint(0, 5)):
            ys = [y for y in F1.Z if F1.post(S, y)]
            if not ys:
                break
            y = rng.choice(ys)
            S = F1.post(S, y)
            blk = h_block(y, T, mode)
            for i, z in enumerate(blk):
                SW = W.post(SW, z)
                if i < len(blk) - 1:
                    assert any(isinstance(v, tuple) and v[0] == 'q' for v in SW), 'no shadow mid-block'
                    assert not any(isinstance(v, tuple) and v[0] in ('K', 'K0') for v in SW)
            assert SW == S, (SW, S)
    return True


def main():
    seed = int(sys.argv[1]); trials = int(sys.argv[2])
    rng = random.Random(seed)
    stats = []
    for tr in range(trials):
        n = rng.randint(2, 5)
        F = rand_filter(rng, n, ['a', 'b'], [0, 1, 2], rng.choice([0.15, 0.25, 0.35]))
        t0 = time.time()
        m = min_states(F, kmax=12)
        for mode in ('dir', 'undir'):
            W, meta = planar_world(F, mode)
            check_blocks(meta['F1'], W, meta, rng)
            det = determinize(W)
            ok_hi = sim_exists(W, m, det)
            ok_lo = (m == 1) or (not sim_exists(W, m - 1, det))
            stats.append((tr, mode, len(F.V), len(F.E), m, len(W.V), len(det['states']),
                          meta['T'], len(meta['drawing']['crossings']), ok_hi, ok_lo))
            print(tr, mode, '|V|=%d |E|=%d min(F)=%d |V_W|=%d |Det_W|=%d T=%d crossings=%d  SAT@min=%s UNSAT@min-1=%s'
                  % stats[-1][2:], '%.1fs' % (time.time() - t0), flush=True)
            assert ok_hi and ok_lo, 'MISMATCH'
    print('ALL OK', len(stats))


if __name__ == '__main__':
    main()
