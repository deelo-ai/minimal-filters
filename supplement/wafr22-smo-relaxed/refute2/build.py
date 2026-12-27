"""Independent re-implementation of the semR1 T1 construction, written from README.md section 2."""
import random
def rand_dfa(ns, gam, rng, pf):
    return dict(S=ns, init=rng.randrange(ns), d={(p, a): rng.randrange(ns) for p in range(ns) for a in gam},
                fin={p for p in range(ns) if rng.random() < pf})
def pad(B, gam):
    S = B['S']; d = {}
    for p in range(S):
        for j in (0, 1):
            for a in gam: d[((p, j), a)] = (B['d'][(p, a)], j)
            d[((p, j), 'e')] = (p, 1 - j)
    return dict(S=[(p, j) for p in range(S) for j in (0, 1)], init=(B['init'], 0), d=d,
                fin={(p, j) for p in B['fin'] for j in (0, 1)})
def states(B): return B['S'] if isinstance(B['S'], list) else list(range(B['S']))
def universal(Bs, sig):
    st = tuple(B['init'] for B in Bs); seen = {st: ''}; Q = [st]
    while Q:
        t = Q.pop(0)
        if not any(t[i] in Bs[i]['fin'] for i in range(len(Bs))): return False, seen[t]
        for a in sig:
            t2 = tuple(Bs[i]['d'][(t[i], a)] for i in range(len(Bs)))
            if t2 not in seen: seen[t2] = seen[t] + a; Q.append(t2)
    return True, None
def construct(Bs, sig):
    names = []
    def S(x): names.append(x); return len(names) - 1
    q0, z0, zs, zd, racc, beta = [S(x) for x in ('q0', 'z0', 'z*', 'z$', 'racc', 'beta')]
    r = {}; b = {}
    for i, B in enumerate(Bs):
        for p in states(B): r[(i, p)] = S(('r', i, p))
    for i, B in enumerate(Bs):
        for p in states(B):
            if p not in B['fin']: b[(i, p)] = S(('b', i, p))
    col = {q0: {'rho0'}, racc: {'acc'}, beta: {'gam'}, zd: {'acc'}}
    col[z0] = {('rho', i, B['init']) for i, B in enumerate(Bs)}
    col[zs] = {('rho',) + ip for ip in r}
    for ip in r: col[r[ip]] = {('rho',) + ip}
    for ip in b: col[b[ip]] = {('rho',) + ip, 'gam'}
    d = {(q0, '#'): z0, (q0, 'nacc'): racc, (q0, 'nbeta'): beta}
    for ip in r: d[(q0, 'nu%s' % (ip,))] = r[ip]
    for ip in b: d[(q0, 'sg%s' % (ip,))] = b[ip]
    for c in sig: d[(z0, c)] = zs; d[(zs, c)] = zs
    d[(z0, '$')] = zd; d[(zs, '$')] = zd
    for (i, p), x in r.items():
        for c in sig: d[(x, c)] = r[(i, Bs[i]['d'][(p, c)])]
        if p in Bs[i]['fin']: d[(x, '$')] = racc
    for (i, p), x in b.items(): d[(x, 't')] = r[(i, p)]; d[(x, '$')] = beta
    L = sorted({a for (_, a) in d})
    n = len(names)
    F = (n, q0, d, [frozenset(col[q]) for q in range(n)], L)
    return F, 3 + len(r), names
