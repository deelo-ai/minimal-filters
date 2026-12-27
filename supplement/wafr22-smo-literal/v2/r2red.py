# Check of the reduction  (D_1..D_m partial DFAs)  ->  (F, k)  for fm(df->smo) under the
# literal reading R2 of ZS22b Def. 3 (C(F',s) subset C(F,s) for ALL s, hence L(F') = L(F)).
# Claim: min_nd^{R2}(F) <= k  iff  union of L(D_i) = Sigma*,  where k = 1 + sum |D_i|.
# min is decided by exhaustive search over families of k colour-consistent subsets (exact by
# the saturation lemma), independent of the intended construction.
import itertools, random, sys
from collections import deque
from ndgap import survives, consistent

def union_universal(Ds, sig):
    start = tuple(0 for _ in Ds); seen = {start}; dq = deque([start])
    while dq:
        st = dq.popleft()
        if all(p is None for p in st): return False
        for a in range(sig):
            nt = tuple((D[p][a] if p is not None else None) for D, p in zip(Ds, st))
            if all(p is None for p in nt): return False
            if nt not in seen: seen.add(nt); dq.append(nt)
    return True

def build(Ds, sig):
    # states: 0=q0, 1=z0, 2=zstar, then r_{i,p}
    rid = {}; n = 3
    for i, D in enumerate(Ds):
        for p in range(len(D)): rid[(i, p)] = n; n += 1
    letters = list(range(sig)) + ['#'] + [('nu', i, p) for (i, p) in rid]
    L = {x: j for j, x in enumerate(letters)}; m = len(letters)
    delta = [[None] * m for _ in range(n)]
    delta[0][L['#']] = 1
    for (i, p), r in rid.items(): delta[0][L[('nu', i, p)]] = r
    for a in range(sig): delta[1][a] = 2; delta[2][a] = 2
    for (i, p), r in rid.items():
        for a in range(sig):
            t = Ds[i][p][a]
            if t is not None: delta[r][a] = rid[(i, t)]
    # colours: bit 0 = rho_0, bit for (i,p)
    cb = {(i, p): 1 + j for j, (i, p) in enumerate(rid)}
    col = [0] * n; col[0] = 1
    for (i, p), r in rid.items(): col[r] = 1 << cb[(i, p)]
    col[2] = sum(1 << cb[x] for x in rid)
    col[1] = sum(1 << cb[(i, 0)] for i in range(len(Ds)))
    return delta, col, 1 + len(rid)

def min_le(delta, col, k, R2=True):
    n = len(delta); m = len(delta[0])
    cand = [U for U in range(1, 1 << n) if consistent(U, col, n)]
    for fam in itertools.combinations(cand, k):
        cov = 0
        for U in fam: cov |= U
        if cov != (1 << n) - 1: continue
        if survives(fam, delta, n, m, R2): return True, fam
    return False, None

def rand_dfa(s, sig, pdef, rng):
    return [[(rng.randrange(s) if rng.random() < pdef else None) for a in range(sig)] for p in range(s)]

if __name__ == '__main__':
    seed, reps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed); agree = 0; yes = 0; tot = 0
    for r in range(reps):
        md = rng.choice([1, 2, 2, 3]); sig = 2
        Ds = [rand_dfa(rng.choice([1, 2]), sig, rng.choice([0.5, 0.7, 0.9]), rng) for _ in range(md)]
        uni = union_universal(Ds, sig)
        delta, col, k = build(Ds, sig)
        ok, fam = min_le(delta, col, k)
        okm1, _ = min_le(delta, col, k - 1)
        tot += 1; yes += uni
        if ok == uni and not okm1: agree += 1
        else: print('DISAGREE', Ds, 'universal', uni, 'min<=k', ok, 'min<=k-1', okm1, flush=True)
    print('instances', tot, 'universal', yes, 'agree (min<=k iff universal, and min>k-1)', agree)
