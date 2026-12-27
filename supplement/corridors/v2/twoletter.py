"""Two-letter deterministic (partial-injective) family G_n: V0 = V,
 a: i -> i+1 mod n (cyclic shift);  b: 0 -> crash, 1 -> 0, i -> i (i>=2).
Exact min via famsat2 at k = 2^n-2 (and k=2^n-1 sanity)."""
import sys, time
import famsat2 as f
def G(n):
    a = [1 << ((i + 1) % n) for i in range(n)]
    b = [0, 1] + [1 << i for i in range(2, n)]
    return [a, b]
n = int(sys.argv[1]); cm = sys.argv[2]
col = [1 << v for v in range(n)] if cm == "id" else [1] + [2] * (n - 1)
full = (1 << n) - 1
for k in (full - 1, full):
    t = time.time(); r = f.run(G(n), full, col, k)
    print("G_%d %s k=%d reach=%d incompat=%d fams=%d -> %s %.0fs" % (n, cm, k, r[0], r[1], r[2], "SAT" if r[3] else "UNSAT", time.time() - t), flush=True)
