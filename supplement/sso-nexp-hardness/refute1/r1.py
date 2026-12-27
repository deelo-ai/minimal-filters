# Independent re-implementation (refuter #1) of the sso-hard construction, written from PROOF.md only.
import itertools, random, sys
from collections import defaultdict
from pysat.solvers import Cadical153
from pysat.card import CardEnc

class Filt:
    def __init__(s):
        s.col = {}; s.E = defaultdict(set); s.V0 = []; s.Y = set()
    def v(s, name, c): s.col[name] = c
    def e(s, a, y, b):
        assert a in s.col and b in s.col, (a, b)
        s.E[(a, y)].add(b); s.Y.add(y)
    def post(s, S, y):
        out = set()
        for v in S: out |= s.E.get((v, y), set())
        return frozenset(out)
    def ys_of(s, v):
        return [y for (a, y) in s.E if a == v]

def build(l, T, A, r0, Forb, Bad):
    """A: dict (r,a)->r over states R. Forb set of (t,r,s,r2,k) with k in 1..l. Bad set of (t,r)."""
    R = sorted(set([r0] + [x for x in A.values()] + [x for (x, _) in A]))
    F = Filt()
    D = lambda j: ('d', j)
    sinks = ['o0', 'o1', 'X0', 'X1', 'Z0', 'Z1', 'K0', 'K1', 'Mmain', 'MU', 'Su'] + \
            [('MJ', i) for i in range(1, T)] + [('MD', t) for t in range(T)]
    for x in sinks: F.v(('sink', x), ('sc', x))
    S = lambda x: ('sink', x)
    for j in range(l + 1): F.v(('t', j), D(j))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.v(('m', i, a, j), D(j))
    for i in range(1, l + 1):
        for a in (0, 1): F.v(('mp', i, a), D(l))
    F.v('qp', D(l))
    # D trie
    for j in range(l + 1): F.v(('sD', j), D(j))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.v(('mD', i, a, j), D(j))
    for t in range(T):
        for r in R:
            for j in range(l): F.v(('p', t, r, j), D(j))
            F.v(('tau', t, r), D(l))
            for k in range(1, l + 1): F.v(('taup', t, r, k), D(l))
    for io in range(1, T):
        for j in range(l + 1): F.v(('sJ', io, j), D(j))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.v(('mJ', i, a, j), D(j))
    F.v('u', D(l))
    F.V0 = [('t', 0)]
    # M1 generic trie mover
    def trie(top, mem, extra_top=None):
        for j in range(l):
            for a in (0, 1):
                F.e(top(j), a, top(j + 1)); F.e(top(j), a, mem(j + 1, a, j + 1))
                for i in range(1, j + 1):
                    for a2 in (0, 1): F.e(mem(i, a2, j), a, mem(i, a2, j + 1))
    trie(lambda j: ('t', j), lambda i, a, j: ('m', i, a, j))
    q = ('t', l)
    for i in range(1, l + 1):
        for a in (0, 1):
            for k in range(1, l + 1):
                F.e(('m', i, a, l), ('f', k), ('mp', i, a ^ (1 if i == k else 0)))
    for k in range(1, l + 1): F.e(q, ('f', k), 'qp')
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.e(('m', i, a, j), ('sig', i), S('o%d' % a))
    for i in range(1, l + 1):
        for a in (0, 1): F.e(('mp', i, a), ('sig', i), S('o%d' % a))
    for j in range(l + 1): F.e(('t', j), 'mu', S('Mmain'))
    F.e('qp', 'mu', S('Mmain'))
    F.e(q, 'kap', S('K1'))
    # D
    for t in range(T):
        F.e(('t', 0), ('D', t), ('sD', 0)); F.e(('t', 0), ('D', t), ('p', t, r0, 0))
    trie(lambda j: ('sD', j), lambda i, a, j: ('mD', i, a, j))
    for t in range(T):
        for r in R:
            for j in range(l):
                for a in (0, 1):
                    r2 = A[(r, a)]
                    if j + 1 < l: F.e(('p', t, r, j), a, ('p', t, r2, j + 1))
                    else: F.e(('p', t, r, j), a, ('tau', t, r2))
                F.e(('p', t, r, j), 'mu', S(('MD', t)))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.e(('mD', i, a, j), ('sig', i), S('o%d' % a))
    for t in range(T):
        for r in R:
            for k in range(1, l + 1): F.e(('tau', t, r), ('f', k), ('taup', t, r, k))
            for t2 in range(T): F.e(('tau', t, r), ('xi', t2), S('Z1' if t2 == t else 'Z0'))
            F.e(('tau', t, r), ('zeta', t, r), S('X1'))
            if (t, r) in Bad: F.e(('tau', t, r), 'kap', S('K0'))
    for (t, r, s_, r2, k) in Forb:
        F.e(('taup', s_, r2, k), ('zeta', t, r), S('X0'))
    for io in range(1, T):
        F.e(('t', 0), ('J', io), ('sJ', io, 0))
    # junk tries: s^J_{io} top, shared memory mJ
    for io in range(1, T):
        for j in range(l):
            for a in (0, 1):
                F.e(('sJ', io, j), a, ('sJ', io, j + 1)); F.e(('sJ', io, j), a, ('mJ', j + 1, a, j + 1))
        for j in range(l + 1): F.e(('sJ', io, j), 'mu', S(('MJ', io)))
    for j in range(l):
        for i in range(1, j + 1):
            for a2 in (0, 1):
                for a in (0, 1): F.e(('mJ', i, a2, j), a, ('mJ', i, a2, j + 1))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1): F.e(('mJ', i, a, j), ('sig', i), S('o%d' % a))
    F.e(('t', 0), 'ups', 'u'); F.e('u', 'mu', S('MU')); F.e('u', ('sig', 1), S('Su'))
    for x in sinks: F.e(('t', 0), ('om', x), S(x))
    # fooling set K (as strings)
    K = []
    words = lambda L: [tuple(w) for n in range(L + 1) for w in itertools.product((0, 1), repeat=n)]
    K += [w for w in words(l)]
    for io in range(1, T): K += [(('J', io),) + w for w in words(l)]
    for t in range(T): K += [(('D', t),) + w for w in words(l - 1)]
    K += [('ups',)] + [(('om', x),) for x in sinks]
    k = 3 * T * 2 ** l + 11
    assert len(K) == k, (len(K), k)
    return F, K, k, R

def reach(F, s):
    S = frozenset(F.V0)
    for y in s: S = F.post(S, y)
    return S

def check_sso(F):
    seen = {frozenset(F.V0)}; st = [frozenset(F.V0)]; Ys = sorted(F.Y, key=repr)
    while st:
        S = st.pop()
        if len({F.col[v] for v in S}) != 1: return False, S
        for y in Ys:
            P = F.post(S, y)
            if P and P not in seen: seen.add(P); st.append(P)
    return True, len(seen)

def conflict(F, S1, S2):
    # pairs (u,v) reachable from S1 x S2 under common letters; conflict if colours differ
    st = [(u, v) for u in S1 for v in S2]; seen = set(st)
    while st:
        u, v = st.pop()
        if F.col[u] != F.col[v]: return True
        yu = set(F.ys_of(u)) & set(F.ys_of(v))
        for y in yu:
            for u2 in F.E[(u, y)]:
                for v2 in F.E[(v, y)]:
                    if (u2, v2) not in seen: seen.add((u2, v2)); st.append((u2, v2))
    return False

def hct_solve(l, T, A, r0, Forb, Bad):
    G = list(itertools.product((0, 1), repeat=l))
    def typ(g):
        r = r0
        for a in g: r = A[(r, a)]
        return r
    ty = {g: typ(g) for g in G}
    sols = []
    for ass in itertools.product(range(T), repeat=len(G)):
        t = dict(zip(G, ass))
        if any((t[g], ty[g]) in Bad for g in G): continue
        ok = True
        for g in G:
            for k in range(1, l + 1):
                h = tuple(b ^ (1 if i + 1 == k else 0) for i, b in enumerate(g))
                if (t[g], ty[g], t[h], ty[h], k) in Forb: ok = False; break
            if not ok: break
        if ok: return t
    return None

def sat_k(F, k, K=None, timeout=None):
    """Exists closed monochromatic family with k members (== simulator with <= k states)."""
    V = sorted(F.col, key=repr); Ys = sorted(F.Y, key=repr); cols = sorted(set(F.col.values()), key=repr)
    n = [0]
    def nv(): n[0] += 1; return n[0]
    x = {(v, q): nv() for v in V for q in range(k)}
    d = {(q, y, p): nv() for q in range(k) for y in Ys for p in range(k)}
    cc = {(q, c): nv() for q in range(k) for c in cols}
    cl = []
    cl.append([x[(F.V0[0], 0)]]) if len(F.V0) == 1 else [cl.append([x[(v0, 0)]]) for v0 in F.V0]
    for q in range(k):
        for y in Ys:
            for p1 in range(k):
                for p2 in range(p1 + 1, k): cl.append([-d[(q, y, p1)], -d[(q, y, p2)]])
        for c1 in range(len(cols)):
            for c2 in range(c1 + 1, len(cols)): cl.append([-cc[(q, cols[c1])], -cc[(q, cols[c2])]])
    for v in V:
        for q in range(k): cl.append([-x[(v, q)], cc[(q, F.col[v])]])
    for (v, y), succ in F.E.items():
        for q in range(k):
            cl.append([-x[(v, q)]] + [d[(q, y, p)] for p in range(k)])
            for p in range(k):
                for w in succ: cl.append([-x[(v, q)], -d[(q, y, p)], x[(w, p)]])
    if K is not None:
        # sound symmetry breaking: K is a prefix-closed fooling set -> rename so delta(K[i]) = i
        idx = {w: i for i, w in enumerate(K)}
        assert K[0] == ()
        for w, i in idx.items():
            if len(w) > 0:
                cl.append([d[(idx[w[:-1]], w[-1], i)]])
    s = Cadical153(bootstrap_with=cl)
    r = s.solve()
    return r

def family_check(F, l, T, A, r0, tsol, R):
    """Build the (<=) family of PROOF.md section 6 and check Lemma 2.3 conditions directly."""
    G = list(itertools.product((0, 1), repeat=l))
    def typ(g):
        r = r0
        for a in g: r = A[(r, a)]
        return r
    flip = lambda g, k: tuple(b ^ (1 if i + 1 == k else 0) for i, b in enumerate(g))
    fam = []
    for n in range(l):
        for p in itertools.product((0, 1), repeat=n): fam.append(reach(F, p))
    for g in G:
        W = set(reach(F, g)) | set(reach(F, (('D', tsol[g]),) + g))
        # E'_g = V(h f_k) with h = g xor e_k
        W |= set(reach(F, flip(g, 1) + (('f', 1),)))
        for k in range(1, l + 1):
            h = flip(g, k); W.add(('taup', tsol[h], typ(h), k))
        fam.append(frozenset(W))
    for io in range(1, T):
        for n in range(l):
            for p in itertools.product((0, 1), repeat=n): fam.append(reach(F, (('J', io),) + p))
    for g in G:
        others = [t for t in range(T) if t != tsol[g]]
        for io in range(1, T):
            fam.append(reach(F, (('J', io),) + g) | reach(F, (('D', others[io - 1]),) + g))
    for t in range(T):
        for n in range(l):
            for p in itertools.product((0, 1), repeat=n): fam.append(reach(F, (('D', t),) + p))
    fam.append(frozenset({'u'} | {v for v in F.col if isinstance(v, tuple) and v[0] == 'taup'}))
    for v in F.col:
        if isinstance(v, tuple) and v[0] == 'sink': fam.append(frozenset({v}))
    assert all(len({F.col[v] for v in W}) == 1 for W in fam), 'not monochromatic'
    assert any(frozenset(F.V0) <= W for W in fam)
    Ys = sorted(F.Y, key=repr)
    for W in fam:
        for y in Ys:
            P = F.post(W, y)
            if P and not any(P <= W2 for W2 in fam): return False, len(fam), (W, y, P)
    return True, len(set(fam)), None

def rand_inst(rng, l, T, nR, pF, pB):
    R = list(range(nR))
    A = {(r, a): rng.randrange(nR) for r in R for a in (0, 1)}
    Forb = set()
    for t in range(T):
        for r in R:
            for s_ in range(T):
                for r2 in R:
                    for k in range(1, l + 1):
                        if rng.random() < pF: Forb.add((t, r, s_, r2, k))
    Bad = {(t, r) for t in range(T) for r in R if rng.random() < pB}
    return A, 0, Forb, Bad
