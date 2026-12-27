import random, sys, time, itertools
from sso_red import *
from sat_sim import simulate_sat

def rand_inst(l, T, nR, dens, pbad, seed):
    rnd = random.Random(seed)
    R = list(range(nR))
    dl = {(r, b): rnd.randrange(nR) for r in R for b in (0, 1)}
    A = (R, 0, dl)
    Forb = set()
    for t in range(T):
        for r in R:
            for s_ in range(T):
                for r2 in R:
                    for k in range(1, l + 1):
                        if rnd.random() < dens:
                            Forb.add((t, r, s_, r2, k))
    Bad = {(t, r) for t in range(T) for r in R if rnd.random() < pbad}
    return A, Forb, Bad

def check(l, T, nR, dens, pbad, seed, full_clique=True, nosym_also=False):
    A, Forb, Bad = rand_inst(l, T, nR, dens, pbad, seed)
    F, k, sinks = build(l, T, A, Forb, Bad)
    sso, bad = is_sso(F)
    assert sso, bad
    reps = clique_reps(l, T, sinks)
    assert len(reps) == k, (len(reps), k)
    for s in reps:
        assert F.run(s), s
    if full_clique:
        infos = [F.run(s) for s in reps]
        for i, j in itertools.combinations(range(len(reps)), 2):
            assert conflict(F, infos[i], infos[j]), (reps[i], reps[j])
    ex, til = brute_hct(l, T, A, Forb, Bad)
    t0 = time.time()
    res, info = simulate_sat(F, k, reps)
    t1 = time.time()
    out = [l, T, nR, dens, pbad, seed, len(F.col), k, ex, res, round(t1 - t0, 2)]
    if nosym_also:
        res2, _ = simulate_sat(F, k, None)
        out.append(('nosym', res2))
        res3, _ = simulate_sat(F, k - 1, None)
        out.append(('k-1', res3))
    print(*out, flush=True)
    assert ex == res
    return ex

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'small':
        cnt = {True: 0, False: 0}
        for seed in range(int(sys.argv[2]), int(sys.argv[3])):
            l = 2; T = 2 if seed % 3 else 3; nR = 1 + seed % 3
            dens = [0.15, 0.3, 0.45, 0.6][seed % 4]
            ex = check(l, T, nR, dens, 0.15, seed, full_clique=(seed % 5 == 0))
            cnt[ex] += 1
        print('counts', cnt)
    elif mode == 'l3':
        cnt = {True: 0, False: 0}
        for seed in range(int(sys.argv[2]), int(sys.argv[3])):
            dens = [0.1, 0.2, 0.3][seed % 3]
            ex = check(3, 2, 1 + seed % 2, dens, 0.1, seed, full_clique=(seed % 4 == 0))
            cnt[ex] += 1
        print('counts', cnt)
    elif mode == 'nosym':
        for seed in range(int(sys.argv[2]), int(sys.argv[3])):
            check(1, 2, 1, 0.3, 0.1, seed, full_clique=True, nosym_also=True)
