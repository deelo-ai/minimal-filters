# Biased search: deterministic filters where every state is reachable (n exact), many don't-cares.
import itertools, random, sys, time
from ndgap2 import prep, surv, closed_cover_min
def gen(n, m, ncol, pdef, rng, csize):
    while True:
        delta = [[(rng.randrange(n) if rng.random() < pdef else None) for a in range(m)] for q in range(n)]
        seen = {0}; st = [0]
        while st:
            q = st.pop()
            for t in delta[q]:
                if t is not None and t not in seen: seen.add(t); st.append(t)
        if len(seen) == n: break
    col = []
    for q in range(n):
        k = rng.choice(csize); s = rng.sample(range(ncol), k); c = 0
        for x in s: c |= 1 << x
        col.append(c)
    return delta, col
seed, n, m, ncol, pdef, reps, tmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7])
rng = random.Random(seed); hist = {}; gaps = 0; t0 = time.time(); done = 0
for r in range(reps):
    if time.time() - t0 > tmax: break
    delta, col = gen(n, m, ncol, pdef, rng, [1, 1, 2, 2, 3])
    nn, mm, cand, img = prep(delta, col)
    kd = closed_cover_min(delta, nn, mm, cand, img)
    hist[kd] = hist.get(kd, 0) + 1; done += 1
    k = kd - 1
    if k < 2 or len(cand) > 63 or (k >= 5 and len(cand) > 40): continue
    for fam in itertools.combinations(cand, k):
        cov = 0
        for U in fam: cov |= U
        if cov != (1 << nn) - 1: continue
        if surv(fam, delta, nn, mm, img):
            gaps += 1; print('GAP', delta, col, 'd', kd, 'nd<=', k, fam, flush=True); break
print('done', done, 'hist(min_d)', sorted(hist.items()), 'gaps', gaps)
