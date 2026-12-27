import sys, random, time, itertools
from core import *
from build import *

def rinst(rnd, l, T, nR, dens, pbad, mode):
    R = list(range(nR)); dA = {(r, b): rnd.randrange(nR) for r in R for b in (0, 1)}
    A = (R, 0, dA); Forb = set()
    if mode == 'rand':
        for t, r, s, r2, k in itertools.product(range(T), R, range(T), R, range(1, l + 1)):
            if rnd.random() < dens: Forb.add((t, r, s, r2, k))
    elif mode == 'colour':  # proper colouring with random extra
        for t, r, r2, k in itertools.product(range(T), R, R, range(1, l + 1)):
            Forb.add((t, r, t, r2, k))
        for t, r, s, r2, k in itertools.product(range(T), R, range(T), R, range(1, l + 1)):
            if rnd.random() < dens: Forb.add((t, r, s, r2, k))
    elif mode == 'asym':  # one-directional constraints only for k odd
        for t, r, s, r2, k in itertools.product(range(T), R, range(T), R, range(1, l + 1)):
            if k % 2 == 1 and t < s and rnd.random() < dens * 3: Forb.add((t, r, s, r2, k))
    Bad = {(t, r) for t in range(T) for r in R if rnd.random() < pbad}
    return A, Forb, Bad

def one(l, T, nR, dens, pbad, mode, seed, checkfool=True):
    rnd = random.Random(seed)
    A, Forb, Bad = rinst(rnd, l, T, nR, dens, pbad, mode)
    F, k = build(l, T, A, Forb, Bad)
    assert F.sso()
    K = fooling(l, T); assert len(K) == k
    I = [F.run(w) for w in K]; assert all(I)
    if checkfool:
        for a, b in itertools.combinations(range(k), 2): assert conflict(F, I[a], I[b]), (K[a], K[b])
    sol = hct_solve(l, T, A, Forb, Bad)
    t0 = time.time()
    if sol is not None:
        res, err = yes_dfa(l, T, A, Forb, Bad, sol)
        assert res is not None, err
        F2, k2, delta, q0, out = res
        ok, info = check_dfa_simulates(F2, delta, q0, out)
        assert ok, info
        verdict = 'YES-explicit-ok'
        sat = sat_sim(F, k, K)
        assert sat
    else:
        sat = sat_sim(F, k, K)
        verdict = 'NO-UNSAT' if not sat else 'MISMATCH'
    print(l, T, nR, dens, pbad, mode, seed, len(F.col), k, sol is not None, verdict, round(time.time() - t0, 1), flush=True)
    return verdict

if __name__ == '__main__':
    l, T, n0, n1 = map(int, sys.argv[1:5]); mode = sys.argv[5]
    from collections import Counter
    c = Counter()
    for seed in range(n0, n1):
        rnd = random.Random(1000 + seed)
        nR = rnd.choice([1, 2, 3]); dens = rnd.choice([0.05, 0.1, 0.2, 0.35]); pbad = rnd.choice([0, 0.1, 0.3])
        c[one(l, T, nR, dens, pbad, mode, seed, checkfool=(seed % 3 == 0))] += 1
    print(dict(c))
