import sys, random, itertools
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lib"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from mybrute import rand_filter, exact_min, determinise
from filters import Filter
import lazymin
from reduce import bisim_quotient

def to_F(n, A, succ, col, V0, NC):
    tr = [(v, a, w) for v in range(n) for a in range(A) for w in succ[v][a]]
    return Filter.from_transitions(tr, V0, {v: set(col[v]) for v in range(n)}, states=range(n),
                                   observations=range(A), colour_set=range(NC))

def my_check(F, n, A, succ, col, V0, delta, out, bf):
    # map witness indices: bf.syms sorted by repr, bf.colours sorted by repr
    syms = bf.syms; cols = bf.colours
    sets, d, cm = determinise(n, A, succ, col, V0)
    # remap: witness symbol index i corresponds to symbol syms[i]
    sidx = {syms[i]: i for i in range(len(syms))}
    seen = {(0, 0)}; st = [(0, 0)]
    while st:
        S, q = st.pop()
        if cols[out[q]] not in cm[S]: return False
        for a in range(A):
            t = d[S][a]
            if t < 0: continue
            q2 = delta[q][sidx[a]]
            if (t, q2) not in seen: seen.add((t, q2)); st.append((t, q2))
    return True

def main(N, start=0, tl=None):
    bad = 0; tested = 0
    for i in range(start, start + N):
        rng = random.Random(1000003 * i + 7)
        inst = rand_filter(rng)
        n, A, succ, col, V0, NC = inst
        ref, nd = exact_min(*inst)
        if ref is None: continue
        F = to_F(*inst)
        G = bisim_quotient(F)[0]
        tested += 1
        cfgs = [("lazy_prod", lambda H: lazymin.lazy_min(H, verifier="product", seed=1, max_cex=1)),
                ("lazy_anti", lambda H: lazymin.lazy_min(H, verifier="antichain", seed=2, max_cex=3)),
                ("solve_def", lambda H: lazymin.solve(H)),
                ("solve_nodet", lambda H: lazymin.solve(H, det_budget=0, seed=1)),
                ("solve_bfs", lambda H: lazymin.solve(H, symmetry="bfs", seed=1, verifier="antichain")),
                ("solve_nochrom", lambda H: lazymin.solve(H, chromatic=False, cover=False, seed=3)),
                ]
        for name, fn in cfgs:
            for tag, H in (("F", F), ("G", G)):
                if tag == "G" and name not in ("solve_def", "solve_bfs"): continue
                try:
                    r = fn(H)
                except Exception as e:
                    print("EXC", i, name, tag, repr(e), inst); bad += 1; continue
                bfH = lazymin.BitFilter(H)
                ok = True
                if tag == "F":
                    ok = my_check(F, n, A, succ, col, V0, r.witness[0], r.witness[1], bfH)
                if r.min != ref or len(r.witness[0]) != ref or not ok:
                    bad += 1
                    print("MISMATCH", i, name, tag, "lazy", r.min, len(r.witness[0]), "ref", ref, "ok", ok, inst)
    print("tested", tested, "bad", bad)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 0)
