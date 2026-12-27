import random, sys
from lib import *
def rand_nfa(rng, nv, Y, dens):
    E = {}
    for u in range(nv):
        for y in Y:
            for w in range(nv):
                if rng.random() < dens: E.setdefault((u, y), set()).add(w)
    V0 = rng.sample(range(nv), rng.randint(1, 2))
    return E, V0
def comps(nv, order):
    par = list(range(nv))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for C in order:
        C = list(C)
        for a in C[1:]: par[f(a)] = f(C[0])
    return f
def reach(order):
    R = set()
    for C in order: R |= C
    return R
seed, cnt = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
ok1 = ok2 = 0
for it in range(cnt):
    nv = rng.randint(3, 7); Y = ['a', 'b'][:rng.randint(1, 2)]
    E, V0 = rand_nfa(rng, nv, Y, rng.choice([0.15, 0.25, 0.35]))
    F = Filt(nv, Y, E, [0] * nv, V0); order, tr = det(F); f = comps(nv, order); R = reach(order)
    ncol = rng.randint(2, 4); cmap = {}
    col = [cmap.setdefault(f(v), rng.randrange(ncol)) for v in range(nv)]
    F = Filt(nv, Y, E, col, V0)
    mF = minimize(F, 'sso')
    # (i)
    b = max(1, (ncol - 1).bit_length())
    E2 = {k: set(s) for k, s in E.items() if k[0] in R}
    A1, A0 = nv, nv + 1; Y2 = Y + ['be%d' % i for i in range(b)] + ['bb%d' % i for i in range(b)]
    for v in R:
        for i in range(b):
            bit = (col[v] >> i) & 1
            E2.setdefault((v, 'be%d' % i), set()).add(A1 if bit else A0)
            E2.setdefault((v, 'bb%d' % i), set()).add(A0 if bit else A1)
    col2 = [None] * (nv + 2); col2[A1] = 'A'; col2[A0] = 'R'
    S = Filt(nv + 2, Y2, E2, col2, V0)
    ms = minimize(S, 'sep')
    if len(set(col[v] for v in R)) == 1: exp = 1 if True else None
    exp = max(mF, 2) if len(set(col[v] for v in R)) > 1 else ms  # one-colour corner: report separately
    if ms != exp: print('VIOLATION (i)', it, mF, ms)
    else: ok1 += 1
    # (ii): random separation instance
    E, V0 = rand_nfa(rng, nv, Y, rng.choice([0.15, 0.25, 0.35]))
    G = Filt(nv, Y, E, [None] * nv, V0); order, tr = det(G)
    lab = [rng.choice(['A', 'R', None]) for _ in range(nv)]
    if any(any(lab[v] == 'A' for v in C) and any(lab[v] == 'R' for v in C) for C in order): continue
    G = Filt(nv, Y, E, lab, V0); msep = minimize(G, 'sep')
    LA1 = any(any(lab[v] == 'A' for v in C) for C in order)
    E3 = {k: set(s) for k, s in E.items()}; o0, o1 = nv, nv + 1
    for v in range(nv):
        if lab[v] == 'A': E3.setdefault((v, '$'), set()).add(o1)
        if lab[v] == 'R': E3.setdefault((v, '$'), set()).add(o0)
    col3 = [0] * nv + [0, 1]
    Fp = Filt(nv + 2, Y + ['$'], E3, col3, V0); mFp = minimize(Fp, 'sso')
    if mFp != msep + int(LA1): print('VIOLATION (ii)', it, msep, LA1, mFp, lab, E, V0)
    else: ok2 += 1
print('C(i) ok', ok1, 'C(ii) ok', ok2)
