"""F -> F^2 on reduction instances: SAT at k+1 (with fooling set K u {!c0}) vs HCT; and SAT at k for F^2 must be UNSAT."""
import random, sys, itertools
from core import *; from build import *; from test_main import rinst; from comp_lib import compress
rnd = random.Random(int(sys.argv[1])); l, T = int(sys.argv[2]), int(sys.argv[3])
from collections import Counter; c = Counter()
for it in range(int(sys.argv[4])):
    A, Forb, Bad = rinst(rnd, l, T, rnd.choice([1, 2]), rnd.choice([0.1, 0.25]), rnd.choice([0, 0.2]), 'rand')
    F, k = build(l, T, A, Forb, Bad); F2 = compress(F); assert F2.sso()
    K = fooling(l, T); K2 = K + [(('!', F.col[('t', 0)]),)]
    I = [F2.run(w) for w in K2]
    if it % 2 == 0:
        for a, b in itertools.combinations(range(len(K2)), 2): assert conflict(F2, I[a], I[b])
    yes = hct_solve(l, T, A, Forb, Bad) is not None
    s1 = sat_sim(F2, k + 1, K2)
    c[(yes, s1)] += 1; print(it, k, yes, s1, flush=True)
print(dict(c))
