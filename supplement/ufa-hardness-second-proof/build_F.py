"""Construction F(l,T,A,Forb,Bad) of sso-hard README.md Sec. 4, re-implemented from the text only."""
from filt import mk, add_v, add_e
import itertools, random

def build_F(l, T, A, Forb, Bad):
    """A = (R, r0, delta) with delta[(r,a)] for a in '01'. Forb: set of (t,r,s,r2,k), k in 1..l. Bad: set of (t,r)."""
    R, r0, dA = A
    F = mk()
    d = lambda j: ('d', j)
    sinks = ['o0','o1','X0','X1','Z0','Z1','K0','K1','Mmain','MU','Su'] + [('MJ',i) for i in range(T-1)] + [('MD',t) for t in range(T)]
    assert len(sinks) == 2*T + 10
    for x in sinks: add_v(F, ('S', x), ('sink', x))
    S = lambda x: ('S', x)
    bits = '01'
    # main trie
    for j in range(l+1): add_v(F, ('t', j), d(j))
    for j in range(1, l+1):
        for i in range(1, j+1):
            for a in bits: add_v(F, ('m', i, a, j), d(j))
    for i in range(1, l+1):
        for a in bits: add_v(F, ('mp', i, a), d(l))
    add_v(F, ('qp',), d(l))
    # D trie
    for j in range(l+1): add_v(F, ('sD', j), d(j))
    for j in range(1, l+1):
        for i in range(1, j+1):
            for a in bits: add_v(F, ('mD', i, a, j), d(j))
    for t in range(T):
        for r in R:
            for j in range(l): add_v(F, ('p', t, r, j), d(j))
            add_v(F, ('tau', t, r), d(l))
            for k in range(1, l+1): add_v(F, ('tag', t, r, k), d(l))
    # junk
    for io in range(T-1):
        for j in range(l+1): add_v(F, ('sJ', io, j), d(j))
    for j in range(1, l+1):
        for i in range(1, j+1):
            for a in bits: add_v(F, ('mJ', i, a, j), d(j))
    add_v(F, ('u',), d(l))
    # (M1)
    for j in range(l):
        for a in bits:
            add_e(F, ('t', j), a, ('t', j+1)); add_e(F, ('t', j), a, ('m', j+1, a, j+1))
            for i in range(1, j+1):
                for a2 in bits: add_e(F, ('m', i, a2, j), a, ('m', i, a2, j+1))
    # (M2)
    for k in range(1, l+1):
        for i in range(1, l+1):
            for a in bits:
                b = a if i != k else ('1' if a == '0' else '0')
                add_e(F, ('m', i, a, l), ('f', k), ('mp', i, b))
        add_e(F, ('t', l), ('f', k), ('qp',))
    # (M3)
    for j in range(1, l+1):
        for i in range(1, j+1):
            for a in bits: add_e(F, ('m', i, a, j), ('sig', i), S('o'+a))
    for i in range(1, l+1):
        for a in bits: add_e(F, ('mp', i, a), ('sig', i), S('o'+a))
    for j in range(l+1): add_e(F, ('t', j), 'mu', S('Mmain'))
    add_e(F, ('qp',), 'mu', S('Mmain'))
    add_e(F, ('t', l), 'kap', S('K1'))
    # (D1)
    for t in range(T):
        add_e(F, ('t', 0), ('D', t), ('sD', 0)); add_e(F, ('t', 0), ('D', t), ('p', t, r0, 0))
    for j in range(l):
        for a in bits:
            add_e(F, ('sD', j), a, ('sD', j+1)); add_e(F, ('sD', j), a, ('mD', j+1, a, j+1))
            for i in range(1, j+1):
                for a2 in bits: add_e(F, ('mD', i, a2, j), a, ('mD', i, a2, j+1))
            for t in range(T):
                for r in R:
                    r2 = dA[(r, a)]
                    if j+1 < l: add_e(F, ('p', t, r, j), a, ('p', t, r2, j+1))
                    else: add_e(F, ('p', t, r, j), a, ('tau', t, r2))
    # (D2)
    for j in range(1, l+1):
        for i in range(1, j+1):
            for a in bits: add_e(F, ('mD', i, a, j), ('sig', i), S('o'+a))
    for t in range(T):
        for r in R:
            for j in range(l): add_e(F, ('p', t, r, j), 'mu', S(('MD', t)))
    # (D3)
    for t in range(T):
        for r in R:
            for k in range(1, l+1): add_e(F, ('tau', t, r), ('f', k), ('tag', t, r, k))
            for t2 in range(T): add_e(F, ('tau', t, r), ('xi', t2), S('Z1' if t2 == t else 'Z0'))
            add_e(F, ('tau', t, r), ('zeta', t, r), S('X1'))
            if (t, r) in Bad: add_e(F, ('tau', t, r), 'kap', S('K0'))
    # (D4)
    for (t, r, s, r2, k) in Forb:
        add_e(F, ('tag', s, r2, k), ('zeta', t, r), S('X0'))
    # (J)
    for io in range(T-1):
        add_e(F, ('t', 0), ('J', io), ('sJ', io, 0))
        for j in range(l):
            for a in bits:
                add_e(F, ('sJ', io, j), a, ('sJ', io, j+1)); add_e(F, ('sJ', io, j), a, ('mJ', j+1, a, j+1))
        for j in range(l+1): add_e(F, ('sJ', io, j), 'mu', S(('MJ', io)))
    for j in range(l):
        for a in bits:
            for i in range(1, j+1):
                for a2 in bits: add_e(F, ('mJ', i, a2, j), a, ('mJ', i, a2, j+1))
    for j in range(1, l+1):
        for i in range(1, j+1):
            for a in bits: add_e(F, ('mJ', i, a, j), ('sig', i), S('o'+a))
    # (U)
    add_e(F, ('t', 0), 'ups', ('u',)); add_e(F, ('u',), 'mu', S('MU')); add_e(F, ('u',), ('sig', 1), S('Su'))
    # (Omega)
    for x in sinks: add_e(F, ('t', 0), ('om', x), S(x))
    F['V0'] = [('t', 0)]
    k = 3*T*2**l + 11
    # spine P of Sec. U
    P = set()
    P |= {('t', j) for j in range(l+1)} | {('qp',)} | {('sD', j) for j in range(l+1)}
    P |= {v for v in F['col'] if v[0] in ('tag', 'sJ', 'u', 'S')}
    return F, k, P

def K_strings(l, T):
    """The rigid clique K of Lemma 5.3."""
    Kl = []
    allp = [''.join(p) for j in range(l+1) for p in itertools.product('01', repeat=j)]
    for p in allp: Kl.append(tuple(p))
    for io in range(T-1):
        for p in allp: Kl.append((('J', io),) + tuple(p))
    for t in range(T):
        for p in allp:
            if len(p) <= l-1: Kl.append((('D', t),) + tuple(p))
    Kl.append(('ups',))
    sinks = ['o0','o1','X0','X1','Z0','Z1','K0','K1','Mmain','MU','Su'] + [('MJ',i) for i in range(T-1)] + [('MD',t) for t in range(T)]
    for x in sinks: Kl.append((('om', x),))
    return Kl

def rand_hct(l, T, nR, pforb, pbad, rng):
    R = list(range(nR)); r0 = 0
    dA = {(r, a): rng.randrange(nR) for r in R for a in '01'}
    Forb = set()
    for t in range(T):
        for r in R:
            for s in range(T):
                for r2 in R:
                    for k in range(1, l+1):
                        if rng.random() < pforb: Forb.add((t, r, s, r2, k))
    Bad = {(t, r) for t in range(T) for r in R if rng.random() < pbad}
    return (R, r0, dA), Forb, Bad

def rtype(A, g):
    R, r0, dA = A; r = r0
    for a in g: r = dA[(r, a)]
    return r

def hct_solve(l, T, A, Forb, Bad):
    """Brute force / backtracking over t: {0,1}^l -> [T]. Returns a solution dict or None."""
    G = [''.join(p) for p in itertools.product('01', repeat=l)]
    r = {g: rtype(A, g) for g in G}
    def flip(g, k):
        return g[:k-1] + ('1' if g[k-1] == '0' else '0') + g[k:]
    asg = {}
    def ok(g):
        t = asg[g]
        if (t, r[g]) in Bad: return False
        for k in range(1, l+1):
            h = flip(g, k)
            if h in asg:
                if (t, r[g], asg[h], r[h], k) in Forb: return False
                if (asg[h], r[h], t, r[g], k) in Forb: return False
        return True
    def bt(i):
        if i == len(G): return True
        g = G[i]
        for t in range(T):
            asg[g] = t
            if ok(g) and bt(i+1): return True
            del asg[g]
        return False
    return dict(asg) if bt(0) else None
