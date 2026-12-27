"""Refuter check: on every Theorem-A instance all spec colour sets are singletons, hence
(R1 compat + inclusion) => |C(F',s)|=1 for s in L(F): the sso_L constraint is vacuous and
fm(df->sso_L) coincides with fm(df->smo) on these instances."""
import sys, random
sys.path.insert(0, '..')
from dfa import rand_dfa
import redA
rng = random.Random(int(sys.argv[1])); G = 2; tot = 0; bad = 0
for r in range(int(sys.argv[2])):
    As = [rand_dfa(rng, rng.choice([1,2,3,4]), G, rng.choice([0.3,0.5,0.7])) for _ in range(rng.randint(1,4))]
    F, k, b, P = redA.build(As, G)
    tot += 1
    if any(len(c) != 1 for c in F['col'][:F['n']]): bad += 1
print('instances', tot, 'with a non-singleton spec colour set', bad)
