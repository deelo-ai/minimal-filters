"""Random + hill-climb search for m-letter n-vertex filters (identity colours) with min(F)=2^n-1.
Candidate must have |Reach|=2^n-1; then famsat2 decides k=2^n-2 exactly."""
import random, sys, time
import famsat2 as f
n, m, secs, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
random.seed(seed); full = (1 << n) - 1; col = [1 << v for v in range(n)]
t0 = time.time(); tried = 0; found = 0; seen = set(); best = 0
while time.time() - t0 < secs:
    trans = [[random.randint(0, full) for v in range(n)] for y in range(m)]
    init = random.choice([1, full, random.randint(1, full)])
    cur = len(f.reach(trans, init))
    for step in range(300):
        if cur == full: break
        t2 = [r[:] for r in trans]; y = random.randrange(m); v = random.randrange(n)
        t2[y][v] ^= 1 << random.randrange(n)
        c2 = len(f.reach(t2, init))
        if c2 >= cur: trans, cur = t2, c2
    if cur < full: continue
    key = (str(trans), init)
    if key in seen: continue
    seen.add(key); tried += 1
    r = f.run(trans, init, col, full - 1)
    if not r[3]:
        found += 1; print("MIN=2^n-1", trans, init, flush=True)
print("n", n, "m", m, "full-reach candidates", tried, "with min=2^n-1:", found)
