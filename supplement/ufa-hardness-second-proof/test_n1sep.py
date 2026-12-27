"""Round-2: exact min_sep on GENUINE N1 tiling families (n=1), via sepexact (cover encoding on C(ii)(F_N))."""
import sys, random, time
print('note: clique conflict check skipped (proved in README.md S.3prime); SAT only', flush=True)
from n1fam import family, disjoint_clique, hit_le
from tiling import tiling_solve, rand_tiling
from sepexact import exact_min_sep
seed, N, n, dmax, n1 = map(int, sys.argv[1:6]); rng = random.Random(seed); T = 2**(n1+1) - 1
for it in range(N):
    d = rng.randint(1, dmax); Rh, Rv, t0 = rand_tiling(d, rng.choice([0.5, 0.7, 0.9]), rng)
    til = bool(tiling_solve(d, Rh, Rv, t0, n))
    fam, m, K = family(d, Rh, Rv, t0, n)
    fam = sorted(fam); cl = disjoint_clique(fam)
    h_le_K = hit_le(fam, m, K, pin=cl)
    t1 = time.time()
    ms, pin, nc = exact_min_sep(fam, m, n1, D=cl, kmax=(K+1)*(T+1), check_clique=False)
    print(f"n={n} d={d} m={m} |fam|={len(fam)} K={K} |D|={len(cl)} tiling={til} h<=K:{h_le_K} cells={nc} "
          f"min_sep={ms if ms is not None else '>'+str((K+1)*(T+1)-1)} K(T+1)={K*(T+1)} "
          f"[YES iff min_sep<=K(T+1)+P-ish] ({time.time()-t1:.0f}s)", flush=True)
