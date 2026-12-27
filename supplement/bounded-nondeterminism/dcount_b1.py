"""Contrast: with b = 1 (bit addresses) log2 D - 2n grows linearly in n (it is ~ 2n + n), so the
refined bound of Lemma 3.6 genuinely needs b >= 2.  usage: python3 dcount_b1.py"""
import math, random
from blockfilter import Inst
from dcount import D_exact
random.seed(3)
for beta in (1, 2, 3, 4):
    T = [0, 1]
    Rh = {(a, c) for a in T for c in T if random.random() < 0.6}
    Rv = {(a, c) for a in T for c in T if random.random() < 0.6}
    D = D_exact(Inst(1, beta, T, 0, Rh, Rv))
    print(f"b=1 beta={beta} n={beta}: D={D} log2D-2n={math.log2(D)-2*beta:.3f}", flush=True)
