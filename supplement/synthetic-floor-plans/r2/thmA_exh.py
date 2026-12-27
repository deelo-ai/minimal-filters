"""Exhaustive: all simple graphs on ns<=NS segments (connected or not), all nonempty office sets
P (one single-door office per P segment).  Checks Theorem A witness + exact min by own SAT."""
import sys, itertools, json
from collections import Counter
from thmA_check import build, predict, check_D
from nopair_exact import beliefs, exists_k
NS = int(sys.argv[1]); res = Counter(); bad = []
for ns in range(1, NS + 1):
    pairs = list(itertools.combinations(range(ns), 2))
    for m in range(len(pairs) + 1):
        for E in itertools.combinations(pairs, m):
            for r in range(1, ns + 1):
                for P in itertools.combinations(range(ns), r):
                    n, succ = build(ns, E, [[p] for p in P])
                    k, D = predict(ns, succ)
                    if k is None: res['no_P_with_cdoor'] += 1; continue
                    L, d = beliefs(n, succ)
                    ok = check_D(n, succ, *D) and not exists_k(n, L, d, k - 1)
                    res[(ns, k, ok)] += 1
                    if not ok: bad.append((ns, E, P))
print(json.dumps({str(a): b for a, b in sorted(res.items(), key=str)})); print('bad', len(bad), bad[:3])
