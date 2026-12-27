"""Reversible union-semantics worlds (from scratch, track rev-polyk).
A world: n vertices 0..n-1, letters 0..L-1 with involution inv[], delta[z] = dict (partial injection),
delta[inv[z]] = inverse of delta[z].  V0 = start vertices, col[v] = frozenset of colours.
Info state = frozenset of vertices (union semantics)."""
import random
from itertools import product

def random_world(rng, n, npairs, ninvol, density, ncol, nstart, multicol=0.3):
    letters = []; inv = []; delta = []
    def rand_pinj():
        dom = [v for v in range(n) if rng.random() < density]
        img = rng.sample(range(n), len(dom))
        return dict(zip(dom, img))
    def rand_pinvol():
        # partial involution: random matching + fixed points
        vs = [v for v in range(n) if rng.random() < density]
        rng.shuffle(vs); d = {}
        while vs:
            a = vs.pop()
            if vs and rng.random() < 0.7:
                b = vs.pop(); d[a] = b; d[b] = a
            else:
                d[a] = a
        return d
    for _ in range(npairs):
        d = rand_pinj(); di = {b: a for a, b in d.items()}
        z = len(delta); delta.append(d); delta.append(di); inv += [z + 1, z]
    for _ in range(ninvol):
        z = len(delta); delta.append(rand_pinvol()); inv.append(z)
    col = []
    for v in range(n):
        c = {rng.randrange(ncol)}
        if rng.random() < multicol:
            c.add(rng.randrange(ncol))
        col.append(frozenset(c))
    V0 = rng.sample(range(n), nstart)
    return dict(n=n, delta=delta, inv=inv, col=col, V0=V0, ncol=ncol)

def check_rev(W):
    for z, d in enumerate(W['delta']):
        assert len(set(d.values())) == len(d)
        di = W['delta'][W['inv'][z]]
        for a, b in d.items():
            assert di.get(b) == a
    return True

def info_automaton(W):
    delta = W['delta']; L = len(delta)
    s0 = frozenset(W['V0']); states = [s0]; idx = {s0: 0}; trans = {}
    k = 0
    while k < len(states):
        S = states[k]
        for z in range(L):
            T = frozenset(delta[z][v] for v in S if v in delta[z])
            if T:
                if T not in idx:
                    idx[T] = len(states); states.append(T)
                trans[(k, z)] = idx[T]
        k += 1
    C = [frozenset().union(*[W['col'][v] for v in S]) for S in states]
    return states, trans, C

def check_sim(W, Dt, Dout, q0=0):
    """exact BFS over (D-state, info state). Returns (ok, witness word or None)."""
    delta = W['delta']; L = len(delta)
    s0 = (q0, frozenset(W['V0'])); par = {s0: None}; st = [s0]
    from collections import deque
    dq = deque([s0])
    while dq:
        q, S = dq.popleft()
        C = frozenset().union(*[W['col'][v] for v in S])
        if Dout[q] not in C:
            w = []; x = (q, S)
            while par[x] is not None:
                x, z = par[x]; w.append(z)
            return False, w[::-1]
        for z in range(L):
            T = frozenset(delta[z][v] for v in S if v in delta[z])
            if T:
                y = (Dt[q][z], T)
                if y not in par:
                    par[y] = ((q, S), z); dq.append(y)
    return True, None
