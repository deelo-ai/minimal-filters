"""Contrast for Proposition H: on NO instances of Label Cover (2x2 complete bipartite, L=3,
random bijections), the genuine LY set-cover number exceeds |U|+|W|, while the SUBCUBE
embedding (ly_collapse.py) has h = |U|+|W|.  usage: python3 ly_contrast.py SEED COUNT"""
import random, sys, itertools
from ly_collapse import lc_value, legit_cover_number, span, hitting_number
seed, count = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed); L = 3; n = 0
while n < count:
    E = []
    for u in range(2):
        for w in range(2):
            pi = list(range(L)); rng.shuffle(pi); E.append((u, w, tuple(pi)))
    val = lc_value(range(2), range(2), E, L)
    if val == len(E):
        continue
    n += 1
    def pt(side, v, a):
        return tuple([side, v] + [1 if (side == 0 and i == a) else 0 for i in range(L)]
                     + [1 if (side == 1 and i == a) else 0 for i in range(L)])
    pats = []
    for (u, w, pi) in E:
        for b in itertools.product((0, 1), repeat=L):
            pats.append(span([pt(0, u, a) for a in range(L) if b[pi[a]] == 1] +
                             [pt(1, w, c) for c in range(L) if b[c] == 0]))
    h = hitting_number(pats, 2 + 2 * L, 6)
    print(f"NO instance (LC value {val}/4): genuine LY set cover = {legit_cover_number(2, 2, E, L)}, "
          f"subcube h = {h}, |U|+|W| = 4", flush=True)
