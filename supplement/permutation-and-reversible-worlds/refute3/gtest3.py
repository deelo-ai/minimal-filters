# Independent test of Theorem G (own code): exact SAT minimum vs min index of coherent subgroup.
import sys, random, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def comp(p, q): return tuple(q[p[i]] for i in range(len(p)))  # apply p then q
def closure(gens, nV):
    e = tuple(range(nV)); S = {e}; fr = [e]
    while fr:
        x = fr.pop(); 
        for g in gens:
            y = comp(x, g)
            if y not in S: S.add(y); fr.append(y)
    return frozenset(S)
def subgroups(G, nV):
    cyc = {closure([g], nV) for g in G}
    subs = set(cyc); fr = list(cyc)
    while fr:
        H = fr.pop()
        for C in cyc:
            if not C <= H:
                J = closure(list(H | C), nV)
                if J not in subs: subs.add(J); fr.append(J)
    return subs
def img(S, p): return frozenset(p[v] for v in S)
def coherent_min(G, V0, col, nV, colours):
    best = None
    for K in subgroups(G, nV):
        ok = True
        for g in G:
            if not any(all(c in set().union(*[col[v] for v in img(V0, comp(h, g))]) for h in K) for c in colours):
                ok = False; break
        if ok:
            idx = len(G)//len(K)
            best = idx if best is None else min(best, idx)
    return best
def sat_min(letters, V0, col, colours, nmax):
    # information states
    O = [V0]; oid = {V0: 0}; fr = [V0]; trans = {}
    while fr:
        S = fr.pop()
        for zi, p in enumerate(letters):
            T = img(S, p)
            if T not in oid: oid[T] = len(O); O.append(T); fr.append(T)
            trans[(oid[S], zi)] = oid[T]
    for N in range(1, nmax+1):
        cnt = [0]
        def nv(): cnt[0] += 1; return cnt[0]
        t = {(d, z, d2): nv() for d in range(N) for z in range(len(letters)) for d2 in range(N)}
        r = {(d, o): nv() for d in range(N) for o in range(len(O))}
        oc = {(d, c): nv() for d in range(N) for c in colours}
        cl = [[r[(0, 0)]]]
        for d in range(N):
            for c1, c2 in itertools.combinations(colours, 2): cl.append([-oc[(d, c1)], -oc[(d, c2)]])
            for z in range(len(letters)):
                cl.append([t[(d, z, d2)] for d2 in range(N)])
                for a, b in itertools.combinations(range(N), 2): cl.append([-t[(d, z, a)], -t[(d, z, b)]])
            for o in range(len(O)):
                Cset = set().union(*[col[v] for v in O[o]])
                cl.append([-r[(d, o)]] + [oc[(d, c)] for c in colours if c in Cset])
                for z in range(len(letters)):
                    for d2 in range(N):
                        cl.append([-r[(d, o)], -t[(d, z, d2)], r[(d2, trans[(o, z)])]])
        with Cadical153(bootstrap_with=cl) as s:
            if s.solve(): return N
    return None
seed, N, nmax, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = random.Random(seed); mism = 0; hist = {}
for it in range(N):
    nV = rng.randint(2, nmax); colours = [0, 1, 2]
    nl = rng.randint(1, 3)
    perms = []
    for _ in range(nl):
        p = list(range(nV)); rng.shuffle(p); perms.append(tuple(p))
    if mode == 'inv': letters = perms + [tuple(sorted(range(nV), key=lambda i: p[i])) for p in perms]
    elif mode == 'invol':
        letters = []
        for _ in range(nl):
            p = list(range(nV)); idx = list(range(nV)); rng.shuffle(idx)
            for a in range(0, nV-1, 2):
                if rng.random() < .7: p[idx[a]], p[idx[a+1]] = idx[a+1], idx[a]
            letters.append(tuple(p))
        perms = letters
    else: letters = perms
    # random extra redundant letter (product of two generators) to test alphabet-independence
    if mode == 'extra': letters = perms + [comp(perms[0], perms[-1])]
    col = [frozenset(c for c in colours if rng.random() < .45) or frozenset([rng.choice(colours)]) for _ in range(nV)]
    V0 = frozenset(rng.sample(range(nV), rng.randint(1, min(3, nV))))
    G = closure(letters, nV)
    a = coherent_min(G, V0, col, nV, colours); b = sat_min(letters, V0, col, colours, nV)
    hist[b] = hist.get(b, 0) + 1
    if a != b: mism += 1; print('MISMATCH', nV, letters, col, V0, a, b, flush=True)
print('SUMMARY seed', seed, 'mode', mode, 'N', N, 'mismatches', mism, 'hist', hist)
