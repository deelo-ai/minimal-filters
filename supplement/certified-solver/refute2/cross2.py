import sys, random
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import mybrute
from mybrute import exact_min, determinise
from cross import to_F, my_check
import lazymin
from reduce import bisim_quotient
mybrute.LIMIT[0] = 400_000

def rand2(rng):
    n = rng.randint(4, 14); A = rng.choice([2, 2, 3]); NC = rng.choice([2, 3, 3, 4])
    pe = rng.choice([0.5, 0.7, 0.9, 1.0]); pb = rng.choice([0.1, 0.3, 0.5])
    succ = []
    for v in range(n):
        row = []
        for a in range(A):
            s = set()
            if rng.random() < pe:
                s.add(rng.randrange(n))
                while rng.random() < pb: s.add(rng.randrange(n))
            row.append(frozenset(s))
        succ.append(row)
    pm = rng.choice([0.0, 0.0, 0.2])
    col = []
    for v in range(n):
        c = {rng.randrange(NC)}
        if rng.random() < pm: c.add(rng.randrange(NC))
        col.append(frozenset(c))
    V0 = frozenset(rng.sample(range(n), rng.randint(1, min(n, 2))))
    return n, A, succ, col, V0, NC

def main(N, start):
    bad = tested = 0; hist = {}
    for i in range(start, start + N):
        rng = random.Random(7919 * i + 3)
        inst = rand2(rng)
        ref, nd = exact_min(*inst)
        if ref is None: continue
        tested += 1; hist[ref] = hist.get(ref, 0) + 1
        print("inst", i, "ref", ref, "det", nd, flush=True)
        F = to_F(*inst); G = bisim_quotient(F)[0]
        bfF = lazymin.BitFilter(F)
        runs = [("solve", F, dict()), ("solve_bfs_G", G, dict(symmetry="bfs", verifier="antichain", seed=1)),
                ("solve_nodet", F, dict(det_budget=0, seed=1, max_cex=1)),
                ("lazy_min", F, dict(verifier="antichain", seed=1, max_cex=1))]
        for name, H, kw in runs:
            fn = lazymin.lazy_min if name == "lazy_min" else lazymin.solve
            try:
                r = fn(H, **kw)
            except Exception as e:
                bad += 1; print("EXC", i, name, repr(e), inst, flush=True); continue
            ok = my_check(F, *inst[:5], r.witness[0], r.witness[1], lazymin.BitFilter(H))
            if r.min != ref or len(r.witness[0]) != ref or not ok:
                bad += 1; print("MISMATCH", i, name, r.min, len(r.witness[0]), ref, ok, inst, flush=True)
        # anytime: tiny time limits
        for tl in (0.01, 0.1):
            try:
                r = lazymin.solve(F, time_limit=tl)
            except Exception as e:
                bad += 1; print("EXC-anytime", i, tl, repr(e), flush=True); continue
            okub = r.ub is None or (r.ub >= ref and my_check(F, *inst[:5], r.witness[0], r.witness[1], bfF))
            if r.lb > ref or not okub:
                bad += 1; print("ANYTIME", i, tl, r.lb, r.ub, ref, inst, flush=True)
    print("tested", tested, "bad", bad, "hist", sorted(hist.items()))

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
