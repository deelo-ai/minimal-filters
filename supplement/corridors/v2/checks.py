import itertools, math
from shapes import shapes, mult
from math import comb
# Lemma P: for lambda0>=1, l>=2: sum 1/N_j < 1 strictly (n=4..14)
for n in range(4, 15):
    worst = 0
    for s in shapes(n):
        c, l0 = s
        if l0 == 0 or len(c) < 2: continue
        p = list(itertools.accumulate(c)); M = mult(s)
        v = sum(comb(n, x) for x in p) / M
        worst = max(worst, v)
    print("n=%d max over shapes(l0>=1,l>=2) of sum 1/N_j = %.4f" % (n, worst))
# transition monoid of G_n: size, and whether it contains all rank<=n-1 partial injections
def G(n):
    a = tuple((i + 1) % n for i in range(n)); b = tuple([None, 0] + list(range(2, n))); return [a, b]
def comp(f, g):  # first f then g
    return tuple(None if f[i] is None else g[f[i]] for i in range(len(f)))
for n in range(3, 7):
    gens = G(n); idm = tuple(range(n)); M = {idm}; fr = [idm]
    while fr:
        nf = []
        for f in fr:
            for g in gens:
                h = comp(f, g)
                if h not in M: M.add(h); nf.append(h)
        fr = nf
    nonperm = sum(1 for f in M if None in f)
    total = sum(comb(n, k) ** 2 * math.factorial(k) for k in range(n))
    print("G_%d: |M|=%d, non-permutation elements %d of %d in I_n\\S_n" % (n, len(M), nonperm, total))
