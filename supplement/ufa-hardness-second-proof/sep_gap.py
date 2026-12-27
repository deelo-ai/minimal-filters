"""Round-2: families with max pairwise-disjoint subfamily |D| < hitting number h (so the h(T+1) lower bound
is NOT implied by the pinned clique); exact min_sep vs h(T+1)."""
import sys, random, itertools, time
from upper import hit_number
from sepexact import max_disjoint, exact_min_sep
m, n1, N, seed = map(int, sys.argv[1:5]); rng = random.Random(seed); T = 2**(n1+1) - 1
allpat = [''.join(p) for p in itertools.product('01*', repeat=m)]
found = 0; cnt = {}; tries = 0
while found < N and tries < 200000:
    tries += 1
    fam = sorted(set(rng.sample([p for p in allpat if p.count('*') >= m - 2], rng.randint(3, 8))))
    D = max_disjoint(fam); h = hit_number(fam, m)
    if len(D) >= h: continue
    found += 1; t0 = time.time()
    ms, _, nc = exact_min_sep(fam, m, n1, D=D)
    eq = ms == h * (T + 1)
    print(f"m={m} n'={n1} fam={fam} |D|={len(D)} h={h} cells={nc} min_sep={ms} h(T+1)={h*(T+1)} equal={eq} ({time.time()-t0:.1f}s)", flush=True)
    cnt[eq] = cnt.get(eq, 0) + 1
print('summary', cnt, 'tries', tries)
