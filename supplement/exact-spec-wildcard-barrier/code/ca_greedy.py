"""Greedy (randomised tie-breaking, best of R runs) upper bound for CAN(t,m)."""
import sys, itertools, random
import numpy as np
t, m, R = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
pts = np.array(list(itertools.product((0, 1), repeat=m)), dtype=np.int8)
supports = list(itertools.combinations(range(m), t))
# pattern id = (support index, value index); membership: value index of point on support
pw = 1 << np.arange(t)[::-1]
vals = np.stack([pts[:, list(S)] @ pw for S in supports], axis=1)  # npts x nsupp
best = None
rng = random.Random(1)
for r in range(R):
    unc = np.ones((len(supports), 1 << t), dtype=bool); chosen = []
    while unc.any():
        gain = unc[np.arange(len(supports))[None, :], vals].sum(axis=1)
        mx = gain.max(); cand = np.flatnonzero(gain == mx); p = cand[rng.randrange(len(cand))]
        chosen.append(p); unc[np.arange(len(supports)), vals[p]] = False
    best = len(chosen) if best is None else min(best, len(chosen))
print(f'greedy upper bound CAN({t},{m}) <= {best} (best of {R})')
