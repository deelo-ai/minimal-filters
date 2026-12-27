import sys, random, itertools, time
from lib import *
from fn import *
m, n, seed, cnt = map(int, sys.argv[1:5]); rng = random.Random(seed)
T = 2 ** (n + 1) - 1; Pmax = (3 ** (m + 1) - 1) // 2
allp = [''.join(t) for t in itertools.product('01*', repeat=m)]
fams = [sorted(rng.sample(allp, rng.randint(1, min(4, len(allp))))) for _ in range(cnt)]
if len(sys.argv) > 5: fams = [sys.argv[5].split(',')]
for fam in fams:
    F, ids = build(fam, m, n); order, tr = det(F)
    for C in order: cell_label(F, C, 'sso')
    h = hnum(fam, m); t0 = time.time()
    lo = h * T + 3
    lowUNSAT = not sim_sat(F, lo - 1)
    k = lo
    while not sim_sat(F, k): k += 1
    P = k - h * T - 2
    print(fam, 'h', h, 'T', T, 'Pmax', Pmax, '|V|', F.nv, 'cells', len(order), 'min', k, 'P', P,
          'ok' if (lowUNSAT and 1 <= P <= Pmax) else 'VIOLATION', '%.1fs' % (time.time() - t0), flush=True)
