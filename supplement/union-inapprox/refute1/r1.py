"""Refuter #1, independent re-implementation of the lean power filter G[P,k]
(README.md s5.2) from the text, an independent YES simulator F'_g (s5.5) and an
independent exact SAT minimiser.  Nothing imported from ../code.

usage: python3 r1.py SEED TRIALS MODE   (MODE in {sim, exact})
"""
import sys, random, itertools
from pysat.solvers import Cadical153

BITS = '01'


class NFA:
    def __init__(s, nq, I, D, Fin):
        s.nq, s.I, s.D, s.Fin = nq, frozenset(I), D, frozenset(Fin)

    def step(s, S, a):
        o = set()
        for q in S:
            o |= s.D.get((q, a), set())
        return frozenset(o)

    def acc(s, w):
        S = s.I
        for a in w:
            S = s.step(S, a)
        return bool(S & s.Fin)


def rand_nfa(rng, nq, dens):
    D = {}
    for q in range(nq):
        for a in '01#':
            t = {q2 for q2 in range(nq) if rng.random() < dens}
            if t:
                D[(q, a)] = t
    I = {q for q in range(nq) if rng.random() < .5} or {0}
    Fin = {q for q in range(nq) if rng.random() < .5} or {nq - 1}
    return NFA(nq, I, D, Fin)


def table_nfa(T, l, L, kap, rng):
    """NFA accepting v#x iff kap in T[v][x]; plus junk cycles and extra # moves
    that never affect strings of shape v#x with |v|=l,|x|=L."""
    st = {}
    def S(n):
        if n not in st:
            st[n] = len(st)
        return st[n]
    D = {}
    def tr(a, c, b):
        D.setdefault((S(a), c), set()).add(S(b))
    for n in range(l):
        for v in itertools.product(BITS, repeat=n):
            for b in BITS:
                tr(('p',) + v, b, ('p',) + v + (b,))
    for v in itertools.product(BITS, repeat=l):
        tr(('p',) + v, '#', ('q', ''.join(v)))
        for n in range(L):
            for x in itertools.product(BITS, repeat=n):
                for b in BITS:
                    tr(('q', ''.join(v)) + x, b, ('q', ''.join(v)) + x + (b,))
    fin = set()
    for v in itertools.product(BITS, repeat=l):
        for x in itertools.product(BITS, repeat=L):
            if kap in T[''.join(v)][''.join(x)]:
                fin.add(S(('q', ''.join(v)) + x))
    # junk: a cycle reached by # at wrong depth, accepting
    J = S(('junk',))
    for n in range(l):
        if n != l and rng.random() < .5:
            for v in itertools.product(BITS, repeat=n):
                tr(('p',) + v, '#', ('junk',))
    for c in '01#':
        tr(('junk',), c, ('junk',))
    fin.add(J)
    return NFA(len(st), {S(('p',))}, D, fin)


def answers(nfas, l, L):
    A = {}
    for v in itertools.product(BITS, repeat=l):
        v = ''.join(v)
        for x in itertools.product(BITS, repeat=L):
            x = ''.join(x)
            A[(v, x)] = frozenset(k for k, N in enumerate(nfas) if N.acc(v + '#' + x))
    return A


def tau(A, l, L):
    U = [''.join(v) for v in itertools.product(BITS, repeat=l)]
    X = [''.join(v) for v in itertools.product(BITS, repeat=L)]
    def sh(S):
        return all(frozenset.intersection(*[A[(u, x)] for u in S]) for x in X) if S else True
    best = [len(U) + 1, None]
    def rec(i, cls):
        if len(cls) >= best[0]:
            return
        if i == len(U):
            best[0] = len(cls); best[1] = [list(c) for c in cls]; return
        u = U[i]
        for c in cls:
            c.append(u)
            if sh(c):
                rec(i + 1, cls)
            c.pop()
        cls.append([u]); rec(i + 1, cls); cls.pop()
    rec(0, [])
    return best[0], best[1]


def tau_power(A, l, L, k):
    """tau of P^{(x)k}: partition of U^k into sets all of whose projections are shareable."""
    U = [''.join(v) for v in itertools.product(BITS, repeat=l)]
    X = [''.join(v) for v in itertools.product(BITS, repeat=L)]
    Uk = list(itertools.product(U, repeat=k))
    def sh1(S):
        return all(frozenset.intersection(*[A[(u, x)] for u in S]) for x in X)
    def sh(S):
        return all(sh1({t[j] for t in S}) for j in range(k))
    best = [len(Uk) + 1]
    def rec(i, cls):
        if len(cls) >= best[0]:
            return
        if i == len(Uk):
            best[0] = len(cls); return
        u = Uk[i]
        for c in cls:
            c.append(u)
            if sh(c):
                rec(i + 1, cls)
            c.pop()
        cls.append([u]); rec(i + 1, cls); cls.pop()
    rec(0, [])
    return best[0]


# ---------------- G[P,k] from the text of s5.2 ----------------
def code(j, lam):
    return ''.join('1' if (j >> (lam - 1 - d)) & 1 else '0' for d in range(lam))


def build_G(nfas, l, L, k):
    r = len(nfas); lam = (k - 1).bit_length()
    E = {}; col = {}; V0 = set()
    def v(x, c='e'):
        col.setdefault(x, c)
    def e(a, y, b):
        v(a); v(b); E.setdefault((a, y), set()).add(b)
    for K in range(r):
        v(('h', K), 'a%d' % K)
    for K, N in enumerate(nfas):
        v(('s', K, 0)); V0.add(('s', K, 0))
        for i in range((k - 1) * l):
            for b in BITS: e(('s', K, i), b, ('s', K, i + 1))
        for j in range(k):
            for b in BITS:
                for q in N.step(N.I, b):
                    e(('s', K, j * l), b, ('b', K, j, 1, q))
            for i in range(1, l):
                for q in range(N.nq):
                    for b in BITS:
                        for q2 in N.D.get((q, b), ()):
                            e(('b', K, j, i, q), b, ('b', K, j, i + 1, q2))
            srcs = [('b', K, j, l, q) for q in range(N.nq)]
            if j < k - 1:
                for q in range(N.nq):
                    for b in BITS:
                        e(('b', K, j, l, q), b, ('a', K, j, q)); e(('a', K, j, q), b, ('a', K, j, q))
                srcs += [('a', K, j, q) for q in range(N.nq)]
            for sv in srcs:
                for p in N.D.get((sv[-1], '#'), ()):
                    e(sv, '#', ('c', K, j, 0, p) if lam else ('r', K, 0, p))
            cj = code(j, lam)
            for d in range(lam):
                for p in range(N.nq):
                    e(('c', K, j, d, p), cj[d], ('c', K, j, d + 1, p) if d < lam - 1 else ('r', K, 0, p))
        for i in range(L):
            for q in range(N.nq):
                for b in BITS:
                    S = N.D.get((q, b), set())
                    if i < L - 1:
                        for q2 in S: e(('r', K, i, q), b, ('r', K, i + 1, q2))
                    elif S & N.Fin:
                        e(('r', K, i, q), b, ('h', K))
    if k < 2 ** lam:
        ck = code(k, lam); V0.add(('vs',)); v(('vs',))
        for b in BITS: e(('vs',), b, ('vs',))
        lay = lambda t, d: ('W', 0) if d == lam else (t, d)
        e(('vs',), '#', lay('E', 0))
        for d in range(lam):
            for b in BITS:
                if b > ck[d]: e(lay('E', d), b, lay('G', d + 1))
                elif b == ck[d]: e(lay('E', d), b, lay('E', d + 1))
                if d >= 1: e(lay('G', d), b, lay('G', d + 1))
        for i in range(L):
            for b in BITS:
                if i < L - 1: e(('W', i), b, ('W', i + 1))
                else:
                    for K in range(r): e(('W', i), b, ('h', K))
    return dict(E=E, col=col, V0=frozenset(V0), lam=lam)


def post(G, S, y):
    o = set()
    for a in S:
        o |= G['E'].get((a, y), set())
    return frozenset(o)


def colours(G, S):
    return frozenset(G['col'][a] for a in S)


def det_states(G, cap=200000):
    """reachable information states of Det(G)."""
    idx = {G['V0']: 0}; order = [G['V0']]; trans = {}
    i = 0
    while i < len(order):
        S = order[i]
        for y in '01#':
            T = post(G, S, y)
            if T:
                if T not in idx:
                    idx[T] = len(order); order.append(T)
                    if len(order) > cap: raise RuntimeError('cap')
                trans[(idx[S], y)] = idx[T]
        i += 1
    return order, trans


# ---------------- YES simulator F'_g (s5.5), as a function ----------------
def make_sim(nfas, l, L, k, A, g, c):
    r = len(nfas); lam = (k - 1).bit_length()
    U = [''.join(v) for v in itertools.product(BITS, repeat=l)]
    X = [''.join(v) for v in itertools.product(BITS, repeat=L)]
    # T_gamma(j,x): an element of intersection over class gamma_j
    choose = {}
    for cl in range(c):
        mem = [u for u in U if g[u] == cl]
        for x in X:
            if mem:
                I = frozenset.intersection(*[A[(u, x)] for u in mem])
                assert I, 'class not shareable'
                choose[(cl, x)] = min(I)
            else:
                choose[(cl, x)] = 0
    init = ('R', (), '')
    def step(st, y):
        if st[0] == 'R':
            _, gam, p = st
            if y == '#':
                return ('P', tuple(gam) + (0,) * (k - len(gam)), '')
            if len(gam) == k:  # |w| = k l, go to O
                return ('O', gam[:k - 1])
            p2 = p + y
            if len(p2) == l:
                return ('R', gam + (g[p2],), '')
            return ('R', gam, p2)
        if st[0] == 'O':
            if y == '#':
                return ('P', tuple(st[1]) + (0,), '')
            return st
        if st[0] == 'P':
            _, gam, yy = st
            if y == '#':
                return None
            yy += y
            if len(yy) == lam + L:
                j = int(yy[:lam], 2) if lam else 0
                x = yy[lam:]
                return ('H', choose[(gam[j], x)] if j < k else 0)
            return ('P', gam, yy)
        return None
    def out(st):
        return 'a%d' % st[1] if st[0] == 'H' else 'e'
    return init, step, out


def check_sim(G, sim):
    init, step, out = sim
    seen = {(G['V0'], init)}; stack = [(G['V0'], init)]; Fst = {init}
    while stack:
        S, q = stack.pop()
        if out(q) not in colours(G, S):
            return False, ('colour', S, q)
        for y in '01#':
            T = post(G, S, y)
            if not T: continue
            q2 = step(q, y)
            if q2 is None:
                return False, ('undefined', q, y)
            Fst.add(q2)
            if (T, q2) not in seen:
                seen.add((T, q2)); stack.append((T, q2))
    return True, len(Fst)


def Yb(l, L, k, r, c):
    lam = (k - 1).bit_length()
    return sum(c ** (i // l) * 2 ** (i % l) for i in range(k * l + 1)) + c ** (k - 1) + c ** k * (2 ** (lam + L) - 1) + r


# ---------------- exact minimum by SAT ----------------
def min_sim(G, lo, hi, budget=None):
    order, trans = det_states(G)
    cols = sorted(set(G['col'].values()))
    for K in range(lo, hi + 1):
        if sat_K(order, trans, cols, G, K):
            return K
    return None


def sat_K(order, trans, cols, G, K):
    n = len(order); ys = '01#'
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    R = [[nv() for q in range(K)] for S in range(n)]
    D = {(q, y, q2): nv() for q in range(K) for y in ys for q2 in range(K)}
    C = {(q, c): nv() for q in range(K) for c in cols}
    s = Cadical153()
    s.add_clause([R[0][0]])
    for q in range(K):
        s.add_clause([C[(q, c)] for c in cols])
        for y in ys:
            for a in range(K):
                for b in range(a + 1, K):
                    s.add_clause([-D[(q, y, a)], -D[(q, y, b)]])
    for S in range(n):
        CS = colours(G, order[S])
        for q in range(K):
            for c in cols:
                if c not in CS:
                    s.add_clause([-R[S][q], -C[(q, c)]])
            for y in ys:
                if (S, y) in trans:
                    T = trans[(S, y)]
                    s.add_clause([-R[S][q]] + [D[(q, y, q2)] for q2 in range(K)])
                    for q2 in range(K):
                        s.add_clause([-R[S][q], -D[(q, y, q2)], R[T][q2]])
    res = s.solve(); s.delete(); return res


def main():
    seed, trials, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = random.Random(seed)
    stats = {}
    for t in range(trials):
        l = rng.choice([1, 2]); L = rng.choice([1, 2]); r = rng.choice([2, 3])
        kind = rng.choice(['table', 'random'] if mode != 'slot' else ['slot'])
        if kind == 'slot':
            l = 2; L = rng.choice([1, 2]); r = rng.choice([2, 3])
        if kind in ('table', 'slot'):
            U = [''.join(v) for v in itertools.product(BITS, repeat=l)]
            X = [''.join(v) for v in itertools.product(BITS, repeat=L)]
            T = {u: {x: frozenset(rng.sample(range(r), rng.randint(1, r))) for x in X} for u in U}
            if kind == 'slot':
                for x in X:
                    if rng.random() < .2:
                        for u in U: T[u][x] = frozenset(range(r))
                    else:
                        s_ = rng.randint(2, r); ed = rng.sample(U, s_)
                        for u in U: T[u][x] = frozenset(i for i in range(s_) if ed[i] != u)
                kind = 'table'
            nfas = [table_nfa(T, l, L, K, rng) for K in range(r)]
        else:
            while True:
                nfas = [rand_nfa(rng, rng.randint(2, 4), .4) for _ in range(r)]
                A = answers(nfas, l, L)
                if all(A.values()): break
        A = answers(nfas, l, L)
        assert all(A.values())
        if kind == 'table':
            assert all(A[(u, x)] == T[u][x] for u in T for x in T[u])
        ta, part = tau(A, l, L)
        g = {u: i for i, cl in enumerate(part) for u in cl}
        k = rng.choice([1, 2] if mode in ('exact', 'slot') else [1, 2, 3, 4, 5])
        G = build_G(nfas, l, L, k)
        ok, info = check_sim(G, make_sim(nfas, l, L, k, A, g, ta))
        assert ok, info
        assert info <= Yb(l, L, k, r, ta), (info, Yb(l, L, k, r, ta))
        rec = 'sim-ok'
        if mode in ('exact', 'slot') and k <= 2 and ta ** k * 2 ** (L + 1) < 80:
            tk = tau_power(A, l, L, k)
            order, trans = det_states(G); cols = sorted(set(G['col'].values()))
            assert not sat_K(order, trans, cols, G, tk - 1) if tk > 1 else True
            m = '>=%d' % tk
            rec = 'exact-ok'
            print(t, kind, 'l', l, 'L', L, 'r', r, 'k', k, 'tau', ta, 'tau^k', tk, 'm', m, 'simF', info, flush=True)
        stats[rec] = stats.get(rec, 0) + 1
    print('ALL OK', stats)


if __name__ == '__main__':
    main()
