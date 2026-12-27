"""F[P] exactly as in pfdm.tex Construction con:FP (A1)-(A7); written from the
paper text, not from repository code."""
from flib import *


def build_FP(nfas, l, L):
    r = len(nfas)
    smax = max(l, L - 1, 1)
    Y = ['0', '1', '#', '!'] + ['s%d' % i for i in range(1, smax + 1)] + ['$%d' % k for k in range(1, r + 1)]
    V, col, T = [], {}, {}

    def add(v, c):
        V.append(v); col[v] = frozenset([c])

    def tr(a, y, b):
        T.setdefault((a, y), set()).add(b)
    for j in range(l + 1):
        add(('t', j), 'd%d' % j)
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for b in '01':
                add(('m', i, b, j), 'd%d' % j)
    for k, N in enumerate(nfas):
        for p in range(N.nq):
            for j in range(l + 1):
                add(('nu', k, p, j), 'd%d' % j)
            for j in range(L):
                add(('mu', k, p, j), 'e%d' % j)
                add(('ze', k, p, j), 'e%d' % j)
    for j in range(L):
        add(('w', j), 'e%d' % j)
    for j in range(1, L):
        for i in range(1, j + 1):
            for b in '01':
                add(('n', i, b, j), 'e%d' % j)
    add(('o', '0'), 'b0'); add(('o', '1'), 'b1')
    for k in range(r):
        add(('h', k), 'a%d' % k)
    V0 = {('t', 0)} | {('nu', k, p, 0) for k, N in enumerate(nfas) for p in N.I}
    # (A1)
    for j in range(l):
        for b in '01':
            tr(('t', j), b, ('t', j + 1)); tr(('t', j), b, ('m', j + 1, b, j + 1))
    for k in range(r):
        tr(('t', 0), '$%d' % (k + 1), ('h', k))
    tr(('t', l), '#', ('w', 0))
    # (A2)
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for b in '01':
                if j < l:
                    for b2 in '01':
                        tr(('m', i, b, j), b2, ('m', i, b, j + 1))
                tr(('m', i, b, j), 's%d' % i, ('o', b))
    # (A3),(A6),(A7)
    for k, N in enumerate(nfas):
        for p in range(N.nq):
            for j in range(l):
                for b in '01':
                    for p2 in N.delta.get((p, b), ()):
                        tr(('nu', k, p, j), b, ('nu', k, p2, j + 1))
            for p2 in N.delta.get((p, '#'), ()):
                tr(('nu', k, p, l), '#', ('mu', k, p2, 0))
                tr(('nu', k, p, l), '#', ('ze', k, p2, 0))
            for j in range(L):
                for b in '01':
                    if j < L - 1:
                        for p2 in N.delta.get((p, b), ()):
                            tr(('mu', k, p, j), b, ('mu', k, p2, j + 1))
                    elif N.delta.get((p, b), set()) & N.Fin:
                        tr(('mu', k, p, j), b, ('h', k))
                if j < L - 1:
                    for b in '01':
                        tr(('ze', k, p, j), b, ('ze', k, p, j + 1))
                tr(('ze', k, p, j), '!', ('ze', k, p, 0))
                tr(('ze', k, p, j), '!', ('mu', k, p, 0))
    # (A4),(A5)
    for j in range(L):
        if j < L - 1:
            for b in '01':
                tr(('w', j), b, ('w', j + 1)); tr(('w', j), b, ('n', j + 1, b, j + 1))
        tr(('w', j), '!', ('w', 0))
    for j in range(1, L):
        for i in range(1, j + 1):
            for b in '01':
                if j < L - 1:
                    for b2 in '01':
                        tr(('n', i, b, j), b2, ('n', i, b, j + 1))
                tr(('n', i, b, j), 's%d' % i, ('o', b))
    return dict(V=V, V0=V0, Y=Y, T=T, col=col)


def predicted_output(s, nfas, l, L, A):
    """Lemma FP-table: predicted output of string s (tuple of symbols) or None if crash."""
    r = len(nfas)
    s = list(s)
    if '#' not in s:
        if all(c in '01' for c in s) and len(s) <= l:
            return frozenset(['d%d' % len(s)])
        if len(s) >= 1 and s[-1].startswith('s') and all(c in '01' for c in s[:-1]) and len(s) - 1 <= l:
            i = int(s[-1][1:])
            if 1 <= i <= len(s) - 1:
                return frozenset(['b' + s[i - 1]])
            return None
        if len(s) == 1 and s[0].startswith('$'):
            return frozenset(['a%d' % (int(s[0][1:]) - 1)])
        return None
    h = s.index('#')
    u = s[:h]
    if len(u) != l or not all(c in '01' for c in u):
        return None
    rest = s[h + 1:]
    # rest = rho q [sigma_i]  or rho x
    if '#' in rest or any(c.startswith('$') for c in rest):
        return None
    # split on '!'
    segs = []
    cur = []
    tail = None
    for idx, c in enumerate(rest):
        if c == '!':
            segs.append(cur); cur = []
        elif c in '01':
            cur.append(c)
        else:  # sigma
            if idx != len(rest) - 1:
                return None
            tail = c
    for sg in segs:
        if len(sg) > L - 1:
            return None
    q = cur
    if tail is not None:
        i = int(tail[1:])
        if len(q) > L - 1 or not (1 <= i <= len(q)):
            return None
        return frozenset(['b' + q[i - 1]])
    if len(q) <= L - 1:
        return frozenset(['e%d' % len(q)])
    if len(q) == L:
        return frozenset('a%d' % k for k in A[(''.join(u), ''.join(q))])
    return None
