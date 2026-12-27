"""From-scratch implementation of the reduction HCT -> SSO-PFDM (track sso-hard).

HCT (hypercube tiling) instance: (l, T, A, Forb, Bad)
  l     : dimension, addresses g in {0,1}^l (tuples of bits, index 1..l)
  T     : number of tiles, tiles 0..T-1
  A     : (R, r0, dl) a DFA over {0,1}; r(g) = state after reading g_1..g_l
  Forb  : set of (t, r, s, r2, k), k in 1..l : forbidden "own tile t with type r, neighbour
          g xor e_k has tile s and type r2"
  Bad   : set of (t, r): tile t forbidden on addresses of type r
Question: exists tile map t with (t(g),r(g)) not in Bad and
          (t(g),r(g),t(g^e_k),r(g^e_k),k) not in Forb for all g,k.
"""
import itertools
from collections import defaultdict


class Filter:
    def __init__(self):
        self.col = {}
        self.tr = defaultdict(set)   # (v,y) -> set of v'
        self.V0 = set()
        self.Y = set()

    def add(self, v, c):
        if v in self.col:
            assert self.col[v] == c, (v, c, self.col[v])
        self.col[v] = c

    def t(self, v, y, w):
        assert v in self.col and w in self.col, (v, y, w)
        self.tr[(v, y)].add(w)
        self.Y.add(y)

    def post(self, S, y):
        out = set()
        for v in S:
            out |= self.tr.get((v, y), set())
        return frozenset(out)

    def run(self, s):
        S = frozenset(self.V0)
        for y in s:
            S = self.post(S, y)
        return S


def rdfa(A, g):
    R, r0, dl = A
    r = r0
    for b in g:
        r = dl[(r, b)]
    return r


def build(l, T, A, Forb, Bad):
    R, r0, dl = A
    F = Filter()
    d = lambda j: 'd%d' % j
    sinks = ['o0', 'o1', 'X0', 'X1', 'Z0', 'Z1', 'K0', 'K1', 'Mmain', 'MU', 'Su'] + \
            ['MJ%d' % i for i in range(1, T)] + ['MD%d' % t for t in range(T)]
    for s in sinks:
        F.add(('sink', s), s)
    S = lambda name: ('sink', name)
    # main trie
    F.add(('t', 0), d(0))
    F.V0 = {('t', 0)}
    iota = ('t', 0)
    for j in range(1, l + 1):
        F.add(('t', j), d(j))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1):
                F.add(('m', i, a, j), d(j))
    for i in range(1, l + 1):
        for a in (0, 1):
            F.add(('mp', i, a), d(l))
    F.add(('qp',), d(l))
    q = ('t', l)
    for j in range(l):
        for a in (0, 1):
            F.t(('t', j), a, ('t', j + 1))
            F.t(('t', j), a, ('m', j + 1, a, j + 1))
            for i in range(1, j + 1):
                for a2 in (0, 1):
                    F.t(('m', i, a2, j), a, ('m', i, a2, j + 1))
    for k in range(1, l + 1):
        fk = 'f%d' % k
        for i in range(1, l + 1):
            for a in (0, 1):
                F.t(('m', i, a, l), fk, ('mp', i, a ^ (1 if i == k else 0)))
        F.t(q, fk, ('qp',))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1):
                F.t(('m', i, a, j), 's%d' % i, S('o%d' % a))
    for i in range(1, l + 1):
        for a in (0, 1):
            F.t(('mp', i, a), 's%d' % i, S('o%d' % a))
    for j in range(l + 1):
        F.t(('t', j), 'mu', S('Mmain'))
    F.t(('qp',), 'mu', S('Mmain'))
    F.t(q, 'kappa', S('K1'))
    # D tries
    for j in range(l + 1):
        F.add(('sD', j), d(j))
        for i in range(1, j + 1):
            for a in (0, 1):
                F.add(('mD', i, a, j), d(j))
    for t in range(T):
        for r in R:
            for j in range(l):
                F.add(('tp', t, r, j), d(j))
            F.add(('tau', t, r), d(l))
            for k in range(1, l + 1):
                F.add(('tag', t, r, k), d(l))
    for t in range(T):
        F.t(iota, 'D%d' % t, ('sD', 0))
        F.t(iota, 'D%d' % t, ('tp', t, r0, 0))
    for j in range(l):
        for a in (0, 1):
            F.t(('sD', j), a, ('sD', j + 1))
            F.t(('sD', j), a, ('mD', j + 1, a, j + 1))
            for i in range(1, j + 1):
                for a2 in (0, 1):
                    F.t(('mD', i, a2, j), a, ('mD', i, a2, j + 1))
            for t in range(T):
                for r in R:
                    r2 = dl[(r, a)]
                    if j + 1 < l:
                        F.t(('tp', t, r, j), a, ('tp', t, r2, j + 1))
                    else:
                        F.t(('tp', t, r, j), a, ('tau', t, r2))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1):
                F.t(('mD', i, a, j), 's%d' % i, S('o%d' % a))
    for t in range(T):
        for r in R:
            for j in range(l):
                F.t(('tp', t, r, j), 'mu', S('MD%d' % t))
            for k in range(1, l + 1):
                F.t(('tau', t, r), 'f%d' % k, ('tag', t, r, k))
            for t2 in range(T):
                F.t(('tau', t, r), 'xi%d' % t2, S('Z1' if t == t2 else 'Z0'))
            F.t(('tau', t, r), 'zeta_%d_%s' % (t, r), S('X1'))
            if (t, r) in Bad:
                F.t(('tau', t, r), 'kappa', S('K0'))
    for (t, r, s, r2, k) in Forb:
        F.t(('tag', s, r2, k), 'zeta_%d_%s' % (t, r), S('X0'))
    # make sure all zeta symbols exist (alphabet only matters for completeness)
    # junk tries
    for j in range(l + 1):
        for i in range(1, j + 1):
            for a in (0, 1):
                F.add(('mJ', i, a, j), d(j))
    for ji in range(1, T):
        for j in range(l + 1):
            F.add(('sJ', ji, j), d(j))
        F.t(iota, 'J%d' % ji, ('sJ', ji, 0))
        for j in range(l):
            for a in (0, 1):
                F.t(('sJ', ji, j), a, ('sJ', ji, j + 1))
                F.t(('sJ', ji, j), a, ('mJ', j + 1, a, j + 1))
        for j in range(l + 1):
            F.t(('sJ', ji, j), 'mu', S('MJ%d' % ji))
    for j in range(l):
        for i in range(1, j + 1):
            for a in (0, 1):
                for a2 in (0, 1):
                    F.t(('mJ', i, a2, j), a, ('mJ', i, a2, j + 1))
    for j in range(1, l + 1):
        for i in range(1, j + 1):
            for a in (0, 1):
                F.t(('mJ', i, a, j), 's%d' % i, S('o%d' % a))
    # U
    F.add(('u',), d(l))
    F.t(iota, 'ups', ('u',))
    F.t(('u',), 'mu', S('MU'))
    F.t(('u',), 's1', S('Su'))
    # sink access
    for s in sinks:
        F.t(iota, 'om_' + s, S(s))
    k = 3 * T * 2 ** l + 11
    return F, k, sinks


def clique_reps(l, T, sinks):
    reps = []
    for j in range(l + 1):
        for p in itertools.product((0, 1), repeat=j):
            reps.append(tuple(p))
    for ji in range(1, T):
        for j in range(l + 1):
            for p in itertools.product((0, 1), repeat=j):
                reps.append(('J%d' % ji,) + tuple(p))
    for t in range(T):
        for j in range(l):
            for p in itertools.product((0, 1), repeat=j):
                reps.append(('D%d' % t,) + tuple(p))
    reps.append(('ups',))
    for s in sinks:
        reps.append(('om_' + s,))
    return reps


def reachable_info_states(F):
    start = frozenset(F.V0)
    seen = {start}
    stack = [start]
    Y = sorted(F.Y, key=str)
    while stack:
        S = stack.pop()
        for y in Y:
            P = F.post(S, y)
            if P and P not in seen:
                seen.add(P)
                stack.append(P)
    return seen


def is_sso(F):
    for S in reachable_info_states(F):
        if len({F.col[v] for v in S}) != 1:
            return False, S
    return True, None


def conflict(F, S1, S2):
    """Do two info states conflict (some suffix leads both to nonempty sets of different
    colours)? Assumes SSO-type monochromatic sets."""
    Y = sorted(F.Y, key=str)
    start = (frozenset(S1), frozenset(S2))
    seen = {start}
    stack = [start]
    while stack:
        A, B = stack.pop()
        ca = {F.col[v] for v in A}
        cb = {F.col[v] for v in B}
        if ca != cb:
            return True
        for y in Y:
            A2, B2 = F.post(A, y), F.post(B, y)
            if A2 and B2 and (A2, B2) not in seen:
                seen.add((A2, B2))
                stack.append((A2, B2))
    return False


def brute_hct(l, T, A, Forb, Bad):
    addrs = list(itertools.product((0, 1), repeat=l))
    r = {g: rdfa(A, g) for g in addrs}
    idx = {g: n for n, g in enumerate(addrs)}
    for tl in itertools.product(range(T), repeat=len(addrs)):
        ok = True
        for g in addrs:
            if (tl[idx[g]], r[g]) in Bad:
                ok = False
                break
            for k in range(1, l + 1):
                h = list(g)
                h[k - 1] ^= 1
                h = tuple(h)
                if (tl[idx[g]], r[g], tl[idx[h]], r[h], k) in Forb:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True, tl
    return False, None
