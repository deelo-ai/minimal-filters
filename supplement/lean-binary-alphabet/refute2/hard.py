# thm:B check restricted to instances with min(G) >= 2; per-instance SAT conflict budget,
# undecided instances reported separately (never counted as confirmations).
import random, sys, time
from check import randG, minstates, binG, sim_exists
seed = int(sys.argv[1]); want = int(sys.argv[2]); tlimit = float(sys.argv[3])
rng = random.Random(seed); done = 0; bad = 0; und = 0; stats = {}; t0 = time.time()
while done < want and time.time() - t0 < tlimit:
    nv = rng.randint(2, 5); ny = rng.randint(1, 2); nc = rng.randint(2, 3)
    F, C = randG(rng, nv, ny, nc, rng.choice([0.2, 0.3, 0.45]), rng.random() < 0.4)
    k = minstates(F)
    if k < 2 or k > 3: continue
    n = ny + (1 if rng.random() < 0.25 else 0)
    perm = rng.sample(range(n), ny); e = {y: perm[y] for y in F.Y}
    g0, g1 = rng.sample(list(C) + ['g0', 'g1'], 2)
    B = binG(F, e, n, g0, g1); exp = (n + 1) * k + 1
    up = sim_exists(B, exp, budget=200000)
    lo = sim_exists(B, exp - 1, budget=300000)
    if up is None or lo is None:
        und += 1; print('undecided', n, k, up, lo, flush=True); continue
    ok = up and not lo
    done += 1; stats[(n, k)] = stats.get((n, k), 0) + 1
    if not ok: bad += 1; print('MISMATCH', n, k, up, lo, F.V0, F.tau, F.c, e, g0, g1, flush=True)
print('seed', seed, 'decided', done, 'mismatches', bad, 'undecided', und, sorted(stats.items()), 'time %.0f' % (time.time() - t0), flush=True)
