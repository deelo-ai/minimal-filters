"""Independent exact check of T1 (refuter 3). Written from scratch, imports nothing from semR1.

For the T1 filter F, any R1 simulator with k = #rigid vertices has a Q-family with exactly one rigid
state per member (pigeonhole, re-derived by hand).  Hence min<=k iff some 'hosting' of the non-rigid
states (z0, z*, z$, blockers) into the k rigid-labelled members, colour-consistently, gives a
saturated NFA N_U (Lemma S) that survives on L(F).  We enumerate ALL such hostings (including
hosting sets that are empty or 'useless') and test survival by an exact (q, set-of-members) BFS.
"""
import itertools, random, sys
from multiprocessing import Pool

def rand_dfa(n, gam, rng):
    d = {(p, a): rng.randrange(n) for p in range(n) for a in gam}
    fin = frozenset(p for p in range(n) if rng.random() < 0.5)
    return (n, 0, d, fin)

def univ(Bs, gam):
    st = tuple(B[1] for B in Bs); seen = {st}; todo = [st]
    while todo:
        t = todo.pop()
        if not any(t[i] in Bs[i][3] for i in range(len(Bs))): return False
        for a in gam:
            u = tuple(Bs[i][2][(t[i], a)] for i in range(len(Bs)))
            if u not in seen: seen.add(u); todo.append(u)
    return True

def padit(B, gam):
    n, i0, d, fin = B; d2 = {}
    for p in range(n):
        for j in (0, 1):
            for a in gam: d2[((p, j), a)] = (d[(p, a)], j)
            d2[((p, j), 'e')] = (p, 1 - j)
    return (None, (i0, 0), d2, frozenset((p, j) for p in fin for j in (0, 1)),
            [(p, j) for p in range(n) for j in (0, 1)])

def nopad(B, gam):
    n, i0, d, fin = B
    return (None, i0, dict(d), fin, list(range(n)))

def build(Bs, sig):
    # states: ('q0',),('z0',),('zs',),('zd',),('racc',),('beta',),('r',i,p),('b',i,p)
    D = {}
    D[('q0',), '#'] = ('z0',); D[('q0',), 'nacc'] = ('racc',); D[('q0',), 'nbeta'] = ('beta',)
    tracks = [(i, p) for i, B in enumerate(Bs) for p in B[4]]
    nf = [(i, p) for (i, p) in tracks if p not in Bs[i][3]]
    for (i, p) in tracks: D[('q0',), ('nu', i, p)] = ('r', i, p)
    for (i, p) in nf: D[('q0',), ('sg', i, p)] = ('b', i, p)
    for c in sig:
        D[('z0',), c] = ('zs',); D[('zs',), c] = ('zs',)
    D[('z0',), '$'] = ('zd',); D[('zs',), '$'] = ('zd',)
    for (i, p) in tracks:
        for c in sig: D[('r', i, p), c] = ('r', i, Bs[i][2][(p, c)])
        if p in Bs[i][3]: D[('r', i, p), '$'] = ('racc',)
    for (i, p) in nf:
        D[('b', i, p), 't'] = ('r', i, p); D[('b', i, p), '$'] = ('beta',)
    return D, tracks, nf

def survives(D, fam, letters):
    """fam: list of frozensets of F-states.  Saturated NFA, check survival on L(F)."""
    n = len(fam)
    succ = {}
    for u in range(n):
        for a in letters:
            img = frozenset(D[(q, a)] for q in fam[u] if (q, a) in D)
            if img:
                succ[(u, a)] = frozenset(w for w in range(n) if img <= fam[w])
    init = frozenset(u for u in range(n) if ('q0',) in fam[u])
    if not init: return False
    start = (('q0',), init); seen = {start}; todo = [start]
    while todo:
        q, S = todo.pop()
        for a in letters:
            if (q, a) not in D: continue
            q2 = D[(q, a)]
            S2 = frozenset().union(*[succ.get((u, a), frozenset()) for u in S])
            if not S2: return False
            if (q2, S2) not in seen: seen.add((q2, S2)); todo.append((q2, S2))
    return True

def subsets(xs, allow_empty=True):
    for r in range(0 if allow_empty else 1, len(xs) + 1):
        yield from itertools.combinations(xs, r)

def decide(Bs, sig):
    D, tracks, nf = build(Bs, sig)
    letters = sorted({a for (_, a) in D}, key=str)
    # members: 0=I(q0), 1=A(racc), 2=X(beta), 3..=T(track)
    tix = {t: 3 + j for j, t in enumerate(tracks)}
    k = 3 + len(tracks)
    z0hosts = [tix[(i, B[1])] for i, B in enumerate(Bs)]
    zshosts = list(tix.values())
    bopts = [[(tix[t],), (2,), (tix[t], 2)] for t in nf]
    for z0 in subsets(z0hosts):
        for zs in subsets(zshosts):
            for zd in [(), (1,)]:
                for bs in itertools.product(*bopts):
                    fam = [{('q0',)}, {('racc',)}, {('beta',)}] + [{('r',) + t} for t in tracks]
                    for h in z0: fam[h].add(('z0',))
                    for h in zs: fam[h].add(('zs',))
                    for h in zd: fam[h].add(('zd',))
                    for t, hs in zip(nf, bs):
                        for h in hs: fam[h].add(('b',) + t)
                    fam = [frozenset(x) for x in fam]
                    if survives(D, fam, letters):
                        return True, k, fam
    return False, k, None

def job(args):
    seed, mode = args
    rng = random.Random(seed); gam = ['a', 'b']
    m = rng.choice([1, 2]); sizes = [rng.choice([1, 2]) for _ in range(m)]
    if mode == 'padbig': sizes = rng.choice([[2, 2], [3], [3, 1], [4]])
    if mode == 'nopad': sizes = [rng.choice([1, 2, 3]) for _ in range(rng.choice([1, 2, 3]))]
    Bs0 = [rand_dfa(n, gam, rng) for n in sizes]
    u = univ([(B[0], B[1], B[2], B[3]) for B in Bs0], gam)
    if mode in ('pad', 'padbig'): Bs = [padit(B, gam) for B in Bs0]; sig = gam + ['e']
    else: Bs = [nopad(B, gam) for B in Bs0]; sig = gam
    ok, k, fam = decide(Bs, sig)
    return seed, sizes, u, ok, k

if __name__ == '__main__':
    mode, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    maxtracks = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    seeds = []
    s = s0
    while len(seeds) < n:
        rng = random.Random(s); m = rng.choice([1, 2]); sizes = [rng.choice([1, 2]) for _ in range(m)]
        if mode == 'padbig': sizes = rng.choice([[2, 2], [3], [3, 1], [4]])
        if mode == 'nopad': sizes = [rng.choice([1, 2, 3]) for _ in range(rng.choice([1, 2, 3]))]
        tr = sum(sizes) * (1 if mode == 'nopad' else 2)
        if tr <= maxtracks: seeds.append(s)
        s += 1
    stats = {}
    with Pool(4) as P:
        for seed, sizes, u, ok, k in P.imap_unordered(job, [(x, mode) for x in seeds]):
            stats[(u, ok)] = stats.get((u, ok), 0) + 1
            print(seed, sizes, 'universal', u, 'min<=k', ok, 'k', k, flush=True)
    print('SUMMARY (universal, min<=k):', stats)
