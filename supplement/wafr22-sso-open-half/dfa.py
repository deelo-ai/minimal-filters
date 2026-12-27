import random, itertools
from collections import deque
def rand_dfa(rng, ns, G, pf=0.5):
    d = {(p, a): rng.randrange(ns) for p in range(ns) for a in range(G)}
    fin = set(p for p in range(ns) if rng.random() < pf)
    return dict(S=ns, d=d, fin=fin, init=0)
def pad(B, G):
    # alphabet G letters + e (index G); states (p,j) -> 2p+j
    d = {}
    for p in range(B['S']):
        for j in (0, 1):
            for a in range(G):
                d[(2*p+j, a)] = 2*B['d'][(p, a)] + j
            d[(2*p+j, G)] = 2*p + 1 - j
    return dict(S=2*B['S'], d=d, fin=set(2*p+j for p in B['fin'] for j in (0, 1)), init=0)
def universal(Bs, G):
    """returns (True,None) or (False, shortest witness) over alphabet range(G)"""
    st = tuple(B['init'] for B in Bs); seen = {st: ()}; dq = deque([st])
    while dq:
        t = dq.popleft()
        if not any(t[i] in Bs[i]['fin'] for i in range(len(Bs))): return False, seen[t]
        for a in range(G):
            t2 = tuple(Bs[i]['d'][(t[i], a)] for i in range(len(Bs)))
            if t2 not in seen: seen[t2] = seen[t] + (a,); dq.append(t2)
    return True, None
