import sys, time
from wn import W
import famsat2 as f
for n in range(2, int(sys.argv[1]) + 1):
    t = time.time(); k = 1
    full = (1 << n) - 1
    # exact min by ascending search, but start near the top for speed
    lo = max(1, full - 3 if n >= 4 else 1)
    k = lo
    while not f.run(W(n, "abd"), full, [1 << v for v in range(n)], k)[3]: k += 1
    if k == lo and lo > 1: print("warning: lo too high"); 
    print("I_n universal (letters a,b,d; V0=V) n=%d min=%d (2^n-1=%d) %.0fs" % (n, k, full, time.time() - t), flush=True)
