"""Decide whether CA(N; t, m, 2) exists, i.e. h(F_t(m)) <= N, by SAT over all 2^m points (symmetry: none)."""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
t, m, N = map(int, sys.argv[1:4])
pts = list(itertools.product((0, 1), repeat=m))
idx = {p: i + 1 for i, p in enumerate(pts)}
cls = []
for S in itertools.combinations(range(m), t):
    for v in itertools.product((0, 1), repeat=t):
        cls.append([idx[p] for p in pts if all(p[i] == b for i, b in zip(S, v))])
# symmetry breaking: WLOG the all-zero point is chosen (complement columns)
cls.append([idx[tuple([0]*m)]])
card = CardEnc.atmost(lits=list(range(1, len(pts) + 1)), bound=N, top_id=len(pts), encoding=EncType.seqcounter)
t0 = time.time()
with Cadical153(bootstrap_with=cls + card.clauses) as s:
    r = s.solve()
print(f'CA(N={N}; t={t}, m={m}) exists: {r}   ({time.time()-t0:.1f}s)', flush=True)
