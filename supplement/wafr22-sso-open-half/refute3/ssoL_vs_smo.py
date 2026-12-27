"""Refuter 3: on Theorem-A instances, (a) all spec colour sets are singletons, (b) the ssoL CEGAR
check never fires, (c) smo and ssoL give identical answers at budget k. Usage: python3 ssoL_vs_smo.py SEED REPS MAXST"""
import sys, random, time
sys.path.insert(0, '..')
import ssosolve, redA
from dfa import rand_dfa
from fooling import verify
fires = [0]
orig = ssosolve.checkL
def wrapped(F, G, *a, **kw):
    r = orig(F, G, *a, **kw)
    if r: fires[0] += 1
    return r
ssosolve.checkL = wrapped
redA.min_le = ssosolve.min_le
seed, reps, maxst = map(int, sys.argv[1:4]); rng = random.Random(seed); G = 2; stats = {}
for r in range(reps):
    while True:
        As = [rand_dfa(rng, rng.choice([1,2,3]), G, rng.choice([0.3,0.5,0.7])) for _ in range(rng.randint(1,2))]
        if sum(A['S'] for A in As) <= maxst: break
    u, w = redA.universal(As, G)
    F, k, b, P = redA.build(As, G)
    sing = all(len(c) == 1 for c in F['col'][:F['n']])
    t = time.time()
    a = ssosolve.min_le(F, k, 'smo', extra=redA.hint_clauses(P))[0]
    c = ssosolve.min_le(F, k, 'ssoL', extra=redA.hint_clauses(P))[0]
    key = (u, a, c, sing); stats[key] = stats.get(key, 0) + 1
    print(r, [A['S'] for A in As], 'univ', u, 'k', k, 'smo', a, 'ssoL', c, 'singleton', sing, 'checkL_fires', fires[0], '%.1fs' % (time.time()-t), flush=True)
print('SUMMARY (univ,smo<=k,ssoL<=k,allsingleton):', stats, 'total checkL fires', fires[0])
