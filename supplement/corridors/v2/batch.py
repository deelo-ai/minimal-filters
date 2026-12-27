import sys, time
from wn import W
import famsat2 as f
job = sys.argv[1]
def kill(n): return [[(1 << v) if D >> v & 1 else 0 for v in range(n)] for D in range(1 << n)]
t = time.time()
if job == "W5": r = [f.run(W(5), 1, [1, 2, 2, 2, 2], 30)]
if job == "W6": r = [f.run(W(6), 1, [1] + [2] * 5, 62)]
if job == "Wp5": r = [f.run(W(5, "abe"), 31, [1, 2, 2, 2, 2], 30)]
if job == "Wp6": r = [f.run(W(6, "abe"), 63, [1] + [2] * 5, 62)]
if job == "Wp4": r = [f.run(W(4, "abe"), 15, [1, 2, 4, 8], k) for k in (11, 12, 13, 14)]
if job == "H3": r = [f.run([[12, 14, 5, 12], [4, 8, 2, 1], [6, 8, 2, 0]], 1, [1, 2, 4, 8], k) for k in (14, 15)]
if job == "K4": r = [f.run(kill(4), 15, [1, 2, 4, 8], k) for k in (7, 8)]
if job == "K5": r = [f.run(kill(5), 31, [1 << v for v in range(5)], k) for k in (15, 16)]
if job == "K6": r = [f.run(kill(6), 63, [1 << v for v in range(6)], k) for k in (31, 32)]
print(job, r, "%.0fs" % (time.time() - t), flush=True)
