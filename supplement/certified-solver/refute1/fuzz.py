import sys, random, time
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "."))
from lazymin import BitFilter, solve, lazy_min
from mymin import minimum, determinise

def gen(rng):
    n = rng.randint(3, 10); A = rng.randint(1, 3); NC = rng.randint(2, 4)
    pe = rng.choice([0.2, 0.4, 0.7]); 
    succ = [[set() for _ in range(n)] for _ in range(A)]
    for a in range(A):
        for v in range(n):
            for w in range(n):
                if rng.random() < pe * 2.5 / n:
                    succ[a][v].add(w)
    col = [set(rng.sample(range(NC), 1 if rng.random() < 0.85 else 2)) for _ in range(n)]
    init = set(rng.sample(range(n), rng.randint(1, min(3, n))))
    return n, A, NC, succ, col, init

def mycheck(n, A, succ, col, init, delta, out):
    sets, D, cm = determinise(n, A, succ, col, init)
    seen = {(0, 0)}; st = [(0, 0)]
    while st:
        i, q = st.pop()
        if out[q] not in cm[i]: return False
        for a in range(A):
            j = D[i][a]
            if j >= 0:
                p = (j, delta[q][a])
                if p not in seen: seen.add(p); st.append(p)
    return True

def tobf(n, A, NC, succ, col, init):
    sm = [[sum(1 << w for w in succ[a][v]) for v in range(n)] for a in range(A)]
    cm = [sum(1 << o for o in col[v]) for v in range(n)]
    return BitFilter(n=n, syms=list(range(A)), colours=list(range(NC)), succ=sm, col=cm,
                     init=sum(1 << v for v in init))

def main(N, seed0):
    bad = 0; dist = {}
    for it in range(N):
        rng = random.Random(seed0 * 100000 + it)
        n, A, NC, succ, col, init = gen(rng)
        print("it",it,flush=True) if "-v" in sys.argv else None
        sets_, D_, cm_ = determinise(n, A, succ, col, init)
        if len(sets_) > 40: continue
        import signal
        def h(*a): raise TimeoutError
        signal.signal(signal.SIGALRM, h); signal.alarm(10)
        try:
            ref, nd = minimum(n, A, succ, col, init, list(range(NC)), kmax=8)
        except TimeoutError:
            continue
        finally:
            signal.alarm(0)
        if ref is None: continue
        dist[ref] = dist.get(ref, 0) + 1
        cfgs = [dict(), dict(det_budget=0), dict(symmetry="bfs"), dict(det_budget=0, symmetry="bfs", seed=1),
                dict(seed=1, max_cex=1), dict(verifier="antichain", det_budget=0, seed=1),
                dict(budget0=1, seed=2), dict(budget0=1, seed=1, det_budget=0, max_cex=1), dict(budget0=1, seed=1, det_budget=0, symmetry='bfs', verifier='antichain')]
        for cfg in cfgs:
            t=time.time(); r = solve(bf=tobf(n, A, NC, succ, col, init), time_limit=60, **cfg)
            if time.time()-t>5: print("slow", it, cfg, round(time.time()-t,1), ref, nd, flush=True)
            ok = r.optimal and r.min == ref and mycheck(n, A, succ, col, init, *r.witness) and len(r.witness[0]) == ref
            if not ok:
                bad += 1; print("MISMATCH", seed0, it, cfg, r.min, r.lb, r.ub, ref, flush=True)
        for v in ("product", "antichain"):
            r = lazy_min(None, bf=tobf(n, A, NC, succ, col, init), verifier=v, seed=rng.choice([1, 64]))
            if r.min != ref or not mycheck(n, A, succ, col, init, *r.witness):
                bad += 1; print("MISMATCH lazy_min", seed0, it, v, r.min, ref, flush=True)
    print("seed", seed0, "N", N, "bad", bad, "dist", sorted(dist.items()))

main(int(sys.argv[1]), int(sys.argv[2]))
