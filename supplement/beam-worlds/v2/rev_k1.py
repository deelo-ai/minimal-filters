"""Reversible (two-way, no aliasing) worlds with unknown start: tests for Theorem R.
 - truth: min<=1 by the subset construction (core2.k1)
 - Claim A: 'some w refutes colour c'  <=>  exists v0, u in L(v0): all v1 in Sup(v0) avoid c after u
 - Claim B: tuples reachable over vertex a of v0's component = { delta(h(s_j), p_a) : h in H }
"""
import random, sys, itertools
from collections import deque
from core2 import F2, info_states, k1

def inv(z, und):
    return z if und else (z[0], -z[1])

def rand_world(R, und):
    ncomp = R.randint(1, 4); nlet = R.randint(1, 3)
    base = ['x%d' % i for i in range(nlet)]
    letters = base if und else [(b, 1) for b in base] + [(b, -1) for b in base]
    delta = {}      # (v, z) -> v'
    V = []; V0 = []; col = {}
    for c in range(ncomp):
        n = R.randint(1, 5); vs = [(c, i) for i in range(n)]; V += vs
        for b in base:
            if und:   # partial involution: random matching + random fixed points
                perm = vs[:]; R.shuffle(perm)
                i = 0
                while i < len(perm):
                    r = R.random()
                    if r < 0.45 and i + 1 < len(perm):
                        a, bb = perm[i], perm[i + 1]; delta[(a, b)] = bb; delta[(bb, b)] = a; i += 2
                    elif r < 0.75:
                        delta[(perm[i], b)] = perm[i]; i += 1
                    else:
                        i += 1
            else:     # partial injection
                dom = [v for v in vs if R.random() < 0.75]
                img = R.sample(vs, len(dom))
                for a, bb in zip(dom, img):
                    delta[(a, (b, 1))] = bb; delta[(bb, (b, -1))] = a
        for v in vs: col[v] = frozenset(R.sample('PQR', 1 if R.random() < 0.75 else 2))
        V0 += R.sample(vs, 1 if R.random() < 0.8 else min(2, n))
    return V, V0, letters, delta, col

def run(w, v, delta):
    for z in w:
        v = delta.get((v, z))
        if v is None: return None
    return v

def incl(v0, v1, letters, delta):
    """L(v0) subset of L(v1) (prefix-closed languages of deterministic automata)"""
    seen = {(v0, v1)}; dq = deque(seen)
    while dq:
        a, b = dq.popleft()
        for z in letters:
            a2 = delta.get((a, z))
            if a2 is None: continue
            b2 = delta.get((b, z))
            if b2 is None: return False
            if (a2, b2) not in seen: seen.add((a2, b2)); dq.append((a2, b2))
    return True

def reach_tuples(v0, S, letters, delta):
    """BFS over words u in L(v0): tuple (delta(v0,u), delta(s,u) for s in S)"""
    t0 = (v0,) + tuple(S); seen = {t0}; dq = deque([t0])
    while dq:
        t = dq.popleft()
        for z in letters:
            a = delta.get((t[0], z))
            if a is None: continue
            nt = (a,) + tuple(delta[(x, z)] for x in t[1:])   # defined by Sup
            if nt not in seen: seen.add(nt); dq.append(nt)
    return seen

def claimA(V0, letters, delta, col, C):
    refut = set()
    for v0 in V0:
        S = [v1 for v1 in V0 if incl(v0, v1, letters, delta)]
        for t in reach_tuples(v0, S, letters, delta):
            for c in C:
                if all(c not in col[x] for x in t[1:]):   # t[1:] includes v0 itself
                    refut.add(c)
    return refut

def claimB(v0, S, letters, delta, und):
    # spanning tree of v0's component
    p = {v0: []}; dq = deque([v0]); edges = []
    while dq:
        a = dq.popleft()
        for z in letters:
            b = delta.get((a, z))
            if b is None: continue
            edges.append((a, z, b))
            if b not in p: p[b] = p[a] + [z]; dq.append(b)
    rev = lambda w: [inv(z, und) for z in reversed(w)]
    gens = [p[a] + [z] + rev(p[b]) for (a, z, b) in edges]
    # fibres: orbit of each s under generator words
    Om = []
    for s in S:
        orb = {s}; dq = deque([s])
        while dq:
            y = dq.popleft()
            for g in gens:
                y2 = run(g, y, delta)
                assert y2 is not None, 'generator undefined on fibre'
                if y2 not in orb: orb.add(y2); dq.append(y2)
        Om.append(sorted(orb))
    pts = [(j, y) for j in range(len(S)) for y in Om[j]]
    idx = {q: i for i, q in enumerate(pts)}
    def perm(g):
        return tuple(idx[(j, run(g, y, delta))] for (j, y) in pts)
    G = [perm(g) for g in gens]
    ident = tuple(range(len(pts)))
    H = {ident}; dq = deque([ident])
    while dq:
        h = dq.popleft()
        for g in G:
            h2 = tuple(g[h[i]] for i in range(len(pts)))
            if h2 not in H: H.add(h2); dq.append(h2)
    out = set()
    for a in p:
        for h in H:
            tup = [a]
            for j, s in enumerate(S):
                y = pts[h[idx[(j, s)]]][1]
                tup.append(run(p[a], y, delta))
            out.add(tuple(tup))
    return out, len(H)

if __name__ == '__main__':
    s0, N, und = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == 'und'
    badA = badB = 0; nontriv = 0; maxH = 0
    for i in range(N):
        R = random.Random(s0 * 100000 + i)
        V, V0, letters, delta, col = rand_world(R, und)
        E = [(a, z, b) for (a, z), b in delta.items()]
        F = F2(V0, E, {v: col[v] for v in V}, letters)
        order, tr, S0 = info_states(F, collapse=False)
        truth = {c for c in F.C if any(c not in F.out(S) for S in order)}
        A = claimA(V0, letters, delta, col, F.C)
        if truth != A: badA += 1; print('A MISMATCH', i, truth, A)
        if len(truth) == len(F.C): nontriv += 1     # min > 1
        for v0 in V0:
            S = [v1 for v1 in V0 if incl(v0, v1, letters, delta)]
            tB, h = claimB(v0, S, letters, delta, und); maxH = max(maxH, h)
            tT = reach_tuples(v0, S, letters, delta)
            if tB != tT: badB += 1; print('B MISMATCH', i, v0)
    print('worlds', N, 'claimA mismatches', badA, 'claimB mismatches', badB,
          'instances with min>1', nontriv, 'largest group', maxH)
