"""The lean power filter G[P,k] (new construction of track approx-deps) and its
intended YES simulator.  See README.md, Construction G.

G[P,k] has, for each answer kappa, a copy of the cheap-power NFA of Lemma 5.1 of
supplement/union-inapprox-base (skip chain, blocks, after-states with bit self-loops, check chain,
shared run chain), *without* padding and *without* any depth indexing, rigid
tries, probes or re-check symbol.  All vertices have colour 'e' except the
answer sinks h_kappa (colour a_kappa).  Observations: 0, 1, #.
"""
from flib import *


def code(j, lam):
    return format(j, '0%db' % lam) if lam > 0 else ''


def build_G(nfas, l, L, k, share_void=True):
    r = len(nfas)
    lam = (k - 1).bit_length()
    V, col, T = [], {}, {}
    V0 = set()

    def add(v, c='e'):
        V.append(v); col[v] = frozenset([c])

    def tr(a, y, b):
        T.setdefault((a, y), set()).add(b)
    for kap in range(r):
        add(('h', kap), 'a%d' % kap)
    for kap, N in enumerate(nfas):
        Q = range(N.nq)
        for i in range((k - 1) * l + 1):
            add(('s', kap, i))
        V0.add(('s', kap, 0))
        for i in range((k - 1) * l):
            for b in '01':
                tr(('s', kap, i), b, ('s', kap, i + 1))
        for j in range(k):
            for i in range(1, l + 1):
                for q in Q:
                    add(('blk', kap, j, i, q))
            # entry
            for b in '01':
                for q in N.step(N.I, b):
                    tr(('s', kap, j * l), b, ('blk', kap, j, 1, q))
            for i in range(1, l):
                for q in Q:
                    for b in '01':
                        for q2 in N.delta.get((q, b), ()):
                            tr(('blk', kap, j, i, q), b, ('blk', kap, j, i + 1, q2))
            if j < k - 1:
                for q in Q:
                    add(('aft', kap, j, q))
                    for b in '01':
                        tr(('blk', kap, j, l, q), b, ('aft', kap, j, q))
                        tr(('aft', kap, j, q), b, ('aft', kap, j, q))
            # check chain for j
            for d in range(lam):
                for p in Q:
                    add(('chk', kap, j, d, p))
            first = (lambda p: ('chk', kap, j, 0, p)) if lam > 0 else (lambda p: ('run', kap, 0, p))
            srcs = [('blk', kap, j, l, q) for q in Q] + ([('aft', kap, j, q) for q in Q] if j < k - 1 else [])
            for sv in srcs:
                q = sv[-1]
                for p in N.delta.get((q, '#'), ()):
                    tr(sv, '#', first(p))
            cj = code(j, lam)
            for d in range(lam):
                for p in Q:
                    nxt = ('chk', kap, j, d + 1, p) if d < lam - 1 else ('run', kap, 0, p)
                    tr(('chk', kap, j, d, p), cj[d], nxt)
        for i in range(L):
            for q in Q:
                add(('run', kap, i, q))
        for i in range(L):
            for q in Q:
                for b in '01':
                    S = N.delta.get((q, b), set())
                    if i < L - 1:
                        for q2 in S:
                            tr(('run', kap, i, q), b, ('run', kap, i + 1, q2))
                    elif S & N.Fin:
                        tr(('run', kap, i, q), b, ('h', kap))
    if k < 2 ** lam:
        ck = code(k, lam)
        add(('vskip',)); V0.add(('vskip',))
        for b in '01':
            tr(('vskip',), b, ('vskip',))
        for d in range(lam):
            add(('E', d))
            if d >= 1:
                add(('G', d))
        for i in range(L):
            add(('W', i))

        def layer(kind, d):
            return ('W', 0) if d == lam else (kind, d)
        tr(('vskip',), '#', ('E', 0))
        for d in range(lam):
            for b in '01':
                if b > ck[d]:
                    tr(('E', d), b, layer('G', d + 1))
                elif b == ck[d]:
                    tr(('E', d), b, layer('E', d + 1))
                if d >= 1:
                    tr(('G', d), b, layer('G', d + 1))
        for i in range(L):
            for b in '01':
                if i < L - 1:
                    tr(('W', i), b, ('W', i + 1))
                else:
                    for kap in range(r):
                        tr(('W', i), b, ('h', kap))
    return dict(V=V, V0=V0, Y=['0', '1', '#'], T=T, col=col, lam=lam)


def G_size(G):
    nt = sum(len(s) for s in G['T'].values())
    return len(G['V']), nt


def yes_simulator(l, L, k, r, g, c, Tsel):
    """g: dict address->class in range(c); Tsel(cls, x) -> answer index in A for all addresses of class cls.
    Returns deterministic filter (q0, delta, col) built by BFS (only reachable states)."""
    lam = (k - 1).bit_length()
    q0 = ('R', (), '')
    delta, colm = {}, {}
    seen = {q0}
    work = [q0]
    while work:
        q = work.pop()
        if q[0] == 'H':
            colm[q] = frozenset(['a%d' % q[1]]); continue
        colm[q] = frozenset(['e'])
        succ = {}
        if q[0] == 'R':
            cs, p = q[1], q[2]
            for b in '01':
                if len(cs) == k:
                    succ[b] = ('O', cs[:k - 1])
                else:
                    p2 = p + b
                    succ[b] = ('R', cs + (g[p2],), '') if len(p2) == l else ('R', cs, p2)
            gam = tuple(cs) + (0,) * (k - len(cs))
            succ['#'] = ('P', gam, '')
        elif q[0] == 'O':
            for b in '01':
                succ[b] = q
            succ['#'] = ('P', q[1] + (0,), '')
        elif q[0] == 'P':
            gam, y = q[1], q[2]
            for b in '01':
                y2 = y + b
                if len(y2) < lam + L:
                    succ[b] = ('P', gam, y2)
                else:
                    j = int(y2[:lam], 2) if lam else 0
                    x = y2[lam:]
                    succ[b] = ('H', Tsel(gam[j], x) if j < k else 0)
        for a, q2 in succ.items():
            delta[(q, a)] = q2
            if q2 not in seen:
                seen.add(q2); work.append(q2)
    return dict(q0=q0, delta=delta, col=colm, n=len(seen))


def yes_bound(l, L, k, r, c):
    lam = (k - 1).bit_length()
    read = sum(c ** (i // l) * 2 ** (i % l) for i in range(k * l + 1))
    return read + (c ** (k - 1) if k >= 1 else 0) + c ** k * (2 ** (lam + L) - 1) + r
