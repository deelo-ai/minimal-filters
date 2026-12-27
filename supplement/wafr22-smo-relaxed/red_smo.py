"""Reduction for fm(df->smo) under R1 (track semR1).  From union-universality of complete DFAs."""
import random, itertools, sys
from r1core import Filt, min_le, survives

def rand_cdfa(nst, gam, rng, pfin):
    d = {(p, a): rng.randrange(nst) for p in range(nst) for a in gam}
    fin = set(p for p in range(nst) if rng.random() < pfin)
    return (nst, 0, d, fin)

def union_universal(Bs, gam):
    """BFS over tuples; return (True,None) or (False, witness)."""
    start = tuple(B[1] for B in Bs)
    seen = {start: []}; q = [start]
    while q:
        t = q.pop(0)
        if not any(t[i] in Bs[i][3] for i in range(len(Bs))): return False, seen[t]
        for a in gam:
            t2 = tuple(Bs[i][2][(t[i], a)] for i in range(len(Bs)))
            if t2 not in seen: seen[t2] = seen[t] + [a]; q.append(t2)
    return True, None

def pad(B, gam):
    nst, i0, d, fin = B
    d2 = {}
    for p in range(nst):
        for j in (0, 1):
            for a in gam: d2[(2*p+j, a)] = 2*d[(p, a)] + j
            d2[(2*p+j, 'e')] = 2*p + (1-j)
    return (2*nst, 2*i0, d2, set(2*p+j for p in fin for j in (0, 1)))

def build(Bs, sig):
    """Bs: complete DFAs over alphabet sig (list). Returns Filt, k, names."""
    names = []; idx = {}
    def st(nm):
        if nm not in idx: idx[nm] = len(names); names.append(nm)
        return idx[nm]
    q0, z0, zs, zd, racc, beta = st('q0'), st('z0'), st('zs'), st('zd'), st('racc'), st('beta')
    R = {}; Bb = {}
    for i, B in enumerate(Bs):
        for p in range(B[0]):
            R[(i, p)] = st(('r', i, p))
            if p not in B[3]: Bb[(i, p)] = st(('b', i, p))
    delta = {}; col = {}
    rho = {ip: ('rho',) + ip for ip in R}
    delta[(q0, '#')] = z0
    delta[(q0, 'na')] = racc; delta[(q0, 'nb')] = beta
    for ip in R: delta[(q0, ('nu',) + ip)] = R[ip]
    for ip in Bb: delta[(q0, ('sg',) + ip)] = Bb[ip]
    for c in sig:
        delta[(z0, c)] = zs; delta[(zs, c)] = zs
    delta[(z0, '$')] = zd; delta[(zs, '$')] = zd
    for (i, p), r in R.items():
        B = Bs[i]
        for c in sig: delta[(r, c)] = R[(i, B[2][(p, c)])]
        if p in B[3]: delta[(r, '$')] = racc
    for (i, p), b in Bb.items():
        delta[(b, 't')] = R[(i, p)]; delta[(b, '$')] = beta
    col[q0] = {'rho0'}; col[racc] = {'acc'}; col[beta] = {'gam'}; col[zd] = {'acc'}
    col[z0] = {rho[(i, Bs[i][1])] for i in range(len(Bs))}
    col[zs] = set(rho.values())
    for ip, r in R.items(): col[r] = {rho[ip]}
    for ip, b in Bb.items(): col[b] = {rho[ip], 'gam'}
    letters = sorted(set(a for (_, a) in delta), key=str)
    n = len(names)
    F = Filt(n, q0, delta, [frozenset(col[q]) for q in range(n)], letters)
    k = 3 + len(R)
    return F, k, names

def intended_family(Bs, F, names):
    idx = {nm: i for i, nm in enumerate(names)}
    fam = [{idx['q0']}, {idx['racc'], idx['zd']}, {idx['beta']} | {i for i, nm in enumerate(names) if isinstance(nm, tuple) and nm[0] == 'b'}]
    for i, B in enumerate(Bs):
        for p in range(B[0]):
            U = {idx[('r', i, p)], idx['zs']}
            if p == B[1]: U.add(idx['z0'])
            if p not in B[3]: U.add(idx[('b', i, p)])
            fam.append(U)
    return fam

if __name__ == '__main__':
    seed, reps, dopad = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == 'pad'
    MAXST = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    rng = random.Random(seed); gam = ['a', 'b']
    stats = {}
    for r in range(reps):
        while True:
            m = rng.choice([1, 2, 2, 3]); Bs = [rand_cdfa(rng.choice([1, 2]), gam, rng, rng.choice([0.3, 0.5, 0.7])) for _ in range(m)]
            if sum(B[0] for B in Bs) <= MAXST: break
        uni, wit = union_universal(Bs, gam)
        if dopad: Bp = [pad(B, gam) for B in Bs]; sig = gam + ['e']
        else: Bp = Bs; sig = gam
        uni2, _ = union_universal(Bp, sig); assert uni2 == uni
        F, k, names = build(Bp, sig)
        fam = intended_family(Bp, F, names)
        intended_ok = survives(F, fam) is None
        okk, famk, it1 = min_le(F, k)
        okk1, _, it2 = min_le(F, k - 1)
        key = (uni, intended_ok, okk, okk1)
        stats[key] = stats.get(key, 0) + 1
        print(r, 'm', m, 'n', F.n, 'k', k, 'universal', uni, 'intended_survives', intended_ok,
              'min<=k', okk, 'min<=k-1', okk1, 'cegar_its', it1, it2, flush=True)
    print('SUMMARY (universal, intended_family_ok, min<=k, min<=k-1):', stats)
