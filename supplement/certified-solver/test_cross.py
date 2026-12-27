"""Cross-check LazyMin against (a) the repository's determinize-then-SAT minimiser and
(b) the repository's independent exact checker filters.output_simulates, and against
(c) brute force over all complete DFAs for tiny cases.  Both verifiers are exercised.

    python3 test_cross.py [N]
"""
import itertools
import random
import sys

import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "."))
from filters import random_filter, output_simulates
from minimize import sat_min_det
from lazymin import lazy_min, solve, to_filter, BitFilter, InfoRegistry, verify_product, verify_antichain, verify_antichain_reg
from reduce import bisim_quotient


def brute(bf, kmax):
    """smallest k <= kmax such that some complete k-state DFA satisfies (*)."""
    reg = InfoRegistry(bf)
    for k in range(1, kmax + 1):
        for trans in itertools.product(range(k), repeat=k * bf.A):
            delta = [list(trans[q * bf.A:(q + 1) * bf.A]) for q in range(k)]
            for out in itertools.product(range(bf.NC), repeat=k):
                c, _ = verify_product(reg, delta, out, 1)
                if not c:
                    return k
    return None


def main(N=300):
    bad = 0
    for i in range(N):
        rng = random.Random(i)
        n = rng.randint(3, 11)
        F = random_filter(n, ("a", "b") if i % 3 else ("a", "b", "c"), ("r", "g", "b"),
                          p_edge=rng.choice([0.3, 0.5]), p_branch=rng.choice([0.2, 0.4]),
                          n_initial=rng.randint(1, 3), p_multi=rng.choice([0.0, 0.3]),
                          max_colours=2, rng=rng)
        ref = sat_min_det(F, time_limit=20)
        if not ref.optimal:
            continue
        G = bisim_quotient(F)[0]
        for ver, seed, fn, H in (("product", 1, lazy_min, F), ("antichain", 64, lazy_min, F),
                                 ("hybrid", 1, solve, F), ("hybrid", 64, solve, G),
                                 ("antichain", 8, solve, G)):
            if True:
                kw = dict(verifier=ver, seed=seed, max_cex=1 if seed == 1 else 4)
                if fn is solve:
                    kw["det_budget"] = 0 if seed == 1 else 5000
                    kw["symmetry"] = "bfs" if seed == 8 else "clique"
                r = fn(H, **kw)
                W = to_filter(BitFilter(H), *r.witness, Y=F.Y, C=F.C)
                ok = output_simulates(W, F) and W.n == r.min
                if r.min != ref.size or not ok:
                    bad += 1
                    print("MISMATCH", i, ver, seed, r.min, ref.size, ok)
        # verifiers agree on random candidate DFAs
        bf = BitFilter(F)
        reg = InfoRegistry(bf)
        for _ in range(5):
            k = rng.randint(1, 4)
            delta = [[rng.randrange(k) for _ in range(bf.A)] for _ in range(k)]
            out = [rng.randrange(bf.NC) for _ in range(k)]
            c1, _ = verify_product(reg, delta, out)
            c2, _ = verify_antichain(bf, delta, out)
            c3, _ = verify_antichain_reg(InfoRegistry(bf), delta, out)
            if (not c3) != (not c2):
                bad += 1
                print("REG VERIFIER MISMATCH", i)
            W = to_filter(bf, delta, out, Y=F.Y, C=F.C)
            truth = output_simulates(W, F)
            if (not c1) != truth or (not c2) != truth:
                bad += 1
                print("VERIFIER MISMATCH", i)
        if i < 60 and ref.size <= 2 and bf.A <= 2:
            b = brute(bf, 2)
            if b != ref.size:
                bad += 1
                print("BRUTE MISMATCH", i, b, ref.size)
    print("instances", N, "mismatches", bad)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
