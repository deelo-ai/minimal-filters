"""Build F(l,T,A,Forb,Bad) following PROOF.md Sec.4 text literally (independent of sso_red.py)."""
import itertools, random
from core import Fil

def typ(A, g):
    R, r0, dA = A; r = r0
    for b in g: r = dA[r, b]
    return r

def sinks_of(T):
    return ['o0','o1','X0','X1','Z0','Z1','K0','K1','Mmain','MU','Su'] + \
        [('MJ', i) for i in range(1, T)] + [('MD', t) for t in range(T)]

def build(l, T, A, Forb, Bad):
    R, r0, dA = A
    F = Fil(); d = lambda j: ('d', j)
    SK = sinks_of(T)
    for x in SK: F.v(('S', x), ('sinkcol', x))
    S = lambda x: ('S', x)
    for j in range(l + 1): F.v(('t', j), d(j))
    F.V0 = {('t', 0)}
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.v(('m', i, a, j), d(j))
    for i in range(1, l + 1):
        for a in (0, 1): F.v(('m1', i, a), d(l))
    F.v('q1', d(l))
    # D trie
    for j in range(l + 1):
        F.v(('sD', j), d(j))
        for i in range(1, j + 1):
            for a in (0, 1): F.v(('mD', i, a, j), d(j))
    for t in range(T):
        for r in R:
            for j in range(l): F.v(('p', t, r, j), d(j))
            F.v(('tau', t, r), d(l))
            for k in range(1, l + 1): F.v(('tag', t, r, k), d(l))
    for io in range(1, T):
        for j in range(l + 1): F.v(('sJ', io, j), d(j))
    for j in range(l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.v(('mJ', i, a, j), d(j))
    F.v('u', d(l))
    # M1 (generic trie mover)
    def trie(sk, mk):
        for j in range(l):
            for a in (0, 1):
                F.e(sk(j), a, sk(j + 1)); F.e(sk(j), a, mk(j + 1, a, j + 1))
        for j in range(l):
            for i in range(1, j + 1):
                for a2 in (0, 1):
                    for a in (0, 1): F.e(mk(i, a2, j), a, mk(i, a2, j + 1))
    trie(lambda j: ('t', j), lambda i, a, j: ('m', i, a, j))
    q = ('t', l)
    for k in range(1, l + 1):
        for i in range(1, l + 1):
            for a in (0, 1): F.e(('m', i, a, l), ('f', k), ('m1', i, a ^ (i == k)))
        F.e(q, ('f', k), 'q1')
    # M3
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.e(('m', i, a, j), ('sig', i), S('o%d' % a))
    for i in range(1, l + 1):
        for a in (0, 1): F.e(('m1', i, a), ('sig', i), S('o%d' % a))
    for j in range(l + 1): F.e(('t', j), 'mu', S('Mmain'))
    F.e('q1', 'mu', S('Mmain'))
    F.e(q, 'kap', S('K1'))
    # D1
    for t in range(T):
        F.e(('t', 0), ('D', t), ('sD', 0)); F.e(('t', 0), ('D', t), ('p', t, r0, 0))
    trie(lambda j: ('sD', j), lambda i, a, j: ('mD', i, a, j))
    for t in range(T):
        for r in R:
            for j in range(l):
                for a in (0, 1):
                    r2 = dA[r, a]
                    F.e(('p', t, r, j), a, ('p', t, r2, j + 1) if j + 1 < l else ('tau', t, r2))
    # D2
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.e(('mD', i, a, j), ('sig', i), S('o%d' % a))
    for t in range(T):
        for r in R:
            for j in range(l): F.e(('p', t, r, j), 'mu', S(('MD', t)))
    # D3, D4
    for t in range(T):
        for r in R:
            for k in range(1, l + 1): F.e(('tau', t, r), ('f', k), ('tag', t, r, k))
            for t2 in range(T): F.e(('tau', t, r), ('xi', t2), S('Z1' if t2 == t else 'Z0'))
            F.e(('tau', t, r), ('zeta', t, r), S('X1'))
            if (t, r) in Bad: F.e(('tau', t, r), 'kap', S('K0'))
    for (t, r, s, r2, k) in Forb: F.e(('tag', s, r2, k), ('zeta', t, r), S('X0'))
    # J
    for io in range(1, T):
        F.e(('t', 0), ('J', io), ('sJ', io, 0))
        trie(lambda j, io=io: ('sJ', io, j), lambda i, a, j: ('mJ', i, a, j))
        for j in range(l + 1): F.e(('sJ', io, j), 'mu', S(('MJ', io)))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.e(('mJ', i, a, j), ('sig', i), S('o%d' % a))
    # U
    F.e(('t', 0), 'ups', 'u'); F.e('u', 'mu', S('MU')); F.e('u', ('sig', 1), S('Su'))
    for x in SK: F.e(('t', 0), ('om', x), S(x))
    return F, 3 * T * 2 ** l + 11

def fooling(l, T):
    K = []
    for j in range(l + 1): K += [tuple(p) for p in itertools.product((0, 1), repeat=j)]
    for io in range(1, T):
        for j in range(l + 1): K += [(('J', io),) + p for p in itertools.product((0, 1), repeat=j)]
    for t in range(T):
        for j in range(l): K += [(('D', t),) + p for p in itertools.product((0, 1), repeat=j)]
    K.append(('ups',)); K += [(('om', x),) for x in sinks_of(T)]
    return K

def hct_solve(l, T, A, Forb, Bad, all_=False):
    G = list(itertools.product((0, 1), repeat=l)); r = {g: typ(A, g) for g in G}
    sols = []
    for ass in itertools.product(range(T), repeat=len(G)):
        t = dict(zip(G, ass))
        if any((t[g], r[g]) in Bad for g in G): continue
        ok = True
        for g in G:
            for k in range(1, l + 1):
                h = list(g); h[k - 1] ^= 1; h = tuple(h)
                if (t[g], r[g], t[h], r[h], k) in Forb: ok = False; break
            if not ok: break
        if ok:
            if not all_: return t
            sols.append(t)
    return sols if all_ else None

def yes_dfa(l, T, A, Forb, Bad, t):
    """Explicit simulator from the (<=) table, built from closed family W via Lemma 2.3,
    but transitions computed generically: for each member W and symbol y, host = some member
    containing post(W,y) (chosen per the table's intent; we search all members)."""
    F, k = build(l, T, A, Forb, Bad)
    R, r0, dA = A
    G = list(itertools.product((0, 1), repeat=l)); r = {g: typ(A, g) for g in G}
    def flip(g, k_): h = list(g); h[k_ - 1] ^= 1; return tuple(h)
    def M(p):
        j = len(p); return frozenset([('t', j)] + [('m', i, p[i - 1], j) for i in range(1, j + 1)])
    def E(g): return frozenset([('t', l)] + [('m', i, g[i - 1], l) for i in range(1, l + 1)])
    def E1(g): return frozenset(['q1'] + [('m1', i, g[i - 1]) for i in range(1, l + 1)])
    def Dp(p, tt):
        j = len(p)
        s = [('sD', j)] + [('mD', i, p[i - 1], j) for i in range(1, j + 1)]
        s.append(('p', tt, typ(A, p), j) if j < l else ('tau', tt, typ(A, p)))
        return frozenset(s)
    def Jp(io, p):
        j = len(p); return frozenset([('sJ', io, j)] + [('mJ', i, p[i - 1], j) for i in range(1, j + 1)])
    W = []
    for j in range(l):
        for p in itertools.product((0, 1), repeat=j): W.append(M(p))
    for g in G:
        W.append(E(g) | Dp(g, t[g]) | E1(g) | frozenset(('tag', t[flip(g, kk)], r[flip(g, kk)], kk) for kk in range(1, l + 1)))
    for io in range(1, T):
        for j in range(l):
            for p in itertools.product((0, 1), repeat=j): W.append(Jp(io, p))
        for g in G:
            others = [x for x in range(T) if x != t[g]]
            W.append(Jp(io, g) | Dp(g, others[io - 1]))
    for tt in range(T):
        for j in range(l):
            for p in itertools.product((0, 1), repeat=j): W.append(Dp(p, tt))
    W.append(frozenset(['u'] + [v for v in F.col if isinstance(v, tuple) and v[0] == 'tag']))
    from build import sinks_of
    for x in sinks_of(T): W.append(frozenset([('S', x)]))
    assert len(W) == k == len(set(W)), (len(W), k)
    for w in W: assert len({F.col[v] for v in w}) == 1, w
    idx = {w: i for i, w in enumerate(W)}
    delta = {}; Y = F.Y()
    for w in W:
        for y in Y:
            P = F.post(w, y)
            if not P: continue
            hosts = [x for x in W if P <= x]
            if not hosts: return None, ('nohost', w, y, P)
            delta[idx[w], y] = idx[hosts[0]]
    out = {idx[w]: F.col[next(iter(w))] for w in W}
    q0 = idx[[w for w in W if F.V0 <= w][0]]
    return (F, k, delta, q0, out), None
