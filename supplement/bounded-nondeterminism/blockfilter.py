"""Block tiling filter F_b(T) of proof.md, Construction 3.2, written from scratch.

A filter is represented as a union of DFAs (components).  Each component is a dict
  {'init': v0, 'delta': {v: {y: v'}}, 'col': {v: frozenset}}
Vertices are tuples tagged with the component name, so components are disjoint.

Observation symbols:
  ('s', sigma)  block symbol, sigma in range(2**b)
  ('#',)        separator
  ('t', c)      tile c
  ('pi', c)     pi_c
  ('?', i)      query of bit i, 1 <= i <= b*B
  ('h',), ('v',)
Colours: 'I','TILE','BAD','B0','B1'.
"""
import itertools

ALL = frozenset(['I', 'TILE', 'BAD', 'B0', 'B1'])
I_, TILE, BAD = frozenset(['I']), frozenset(['TILE']), frozenset(['BAD'])
BC = {0: frozenset(['B0']), 1: frozenset(['B1'])}


def bit(sigma, iota, b):
    """iota-th bit (1 = most significant) of a b-bit block."""
    return (sigma >> (b - iota)) & 1


def word_bit(w, i, b):
    """bit i (1-indexed) of a block word w (tuple of ints)."""
    j = (i - 1) // b          # block index 0-based
    return bit(w[j], i - j * b, b)


class Inst:
    def __init__(self, b, beta, T, t0, Rh, Rv):
        self.b, self.beta, self.B = b, beta, 2 * beta
        self.T, self.t0, self.Rh, self.Rv = list(T), t0, set(Rh), set(Rv)
        self.S = list(range(2 ** b))
        self.top = 2 ** b - 1
        self.nq = b * self.B

    # ---------- geometry ----------
    def val(self, z):
        v = 0
        for s in z:
            v = v * (2 ** self.b) + s
        return v

    def cell(self, u):
        return (self.val(u[:self.beta]), self.val(u[self.beta:]))

    def hadj(self, u, up):
        (x, y), (xp, yp) = self.cell(u), self.cell(up)
        return yp == y and xp == x + 1

    def vadj(self, u, up):
        (x, y), (xp, yp) = self.cell(u), self.cell(up)
        return xp == x and yp == y + 1

    def bad(self, kind, u, a, up, ap):
        if kind == 'h':
            return self.hadj(u, up) and (a, ap) not in self.Rh
        return self.vadj(u, up) and (a, ap) not in self.Rv

    def Y(self):
        Y = [('s', s) for s in self.S] + [('#',)] + [('t', c) for c in self.T]
        Y += [('pi', c) for c in self.T] + [('?', i) for i in range(1, self.nq + 1)]
        Y += [('h',), ('v',)]
        return Y

    # ---------- the specification (L, S), table of Section 3.1 ----------
    def spec(self):
        Sp = {}
        B, b, S, T = self.B, self.b, self.S, self.T
        words = [()]
        for d in range(1, B + 1):
            words += list(itertools.product(S, repeat=d))
        full = list(itertools.product(S, repeat=B))
        for w in words:
            Sp[tuple(('s', x) for x in w)] = I_
            for i in range(1, self.nq + 1):
                Sp[tuple(('s', x) for x in w) + (('?', i),)] = (
                    BC[word_bit(w, i, b)] if i <= b * len(w) else BAD)
        Sp[(('#',),)] = BAD
        Sp[(('h',),)] = I_
        Sp[(('v',),)] = I_
        for c in T:
            Sp[(('pi', c),)] = TILE
            for d in T:
                Sp[(('pi', c), ('t', d))] = I_ if d == c else BAD
            Sp[(('pi', c), ('t', c), ('?', 1))] = BAD
        for u in full:
            su = tuple(('s', x) for x in u)
            Sp[su + (('#',),)] = TILE
            for a in T:
                pre = su + (('#',), ('t', a))
                Sp[pre] = BAD if (all(x == 0 for x in u) and a != self.t0) else ALL
                for w in words[1:]:
                    Sp[pre + tuple(('s', x) for x in w)] = ALL
                for up in full:
                    pre2 = pre + tuple(('s', x) for x in up) + (('#',),)
                    Sp[pre2] = ALL
                    for ap in T:
                        cl = pre2 + (('t', ap),)
                        Sp[cl] = ALL
                        Sp[cl + (('h',),)] = BAD if self.bad('h', u, a, up, ap) else ALL
                        Sp[cl + (('v',),)] = BAD if self.bad('v', u, a, up, ap) else ALL
        return Sp

    # ---------- the filter (Construction 3.2) ----------
    def components(self):
        comps = {}
        B, b, beta, S, T = self.B, self.b, self.beta, self.S, self.T

        # P
        d, col = {}, {}
        def add(v, cl):
            col[v] = cl; d.setdefault(v, {})
        add('p0', I_); add('psharp', BAD); add('pplus', I_); add('pminus', BAD)
        add('pq', BAD); add('phv', I_)
        for c in T:
            add(('pc', c), TILE)
        d['p0'][('#',)] = 'psharp'
        d['p0'][('h',)] = 'phv'; d['p0'][('v',)] = 'phv'
        for c in T:
            d['p0'][('pi', c)] = ('pc', c)
            for e in T:
                d[('pc', c)][('t', e)] = 'pplus' if e == c else 'pminus'
        d['pplus'][('?', 1)] = 'pq'
        comps['P'] = {'init': 'p0', 'delta': d, 'col': col}

        # Q_j
        for j in range(1, B + 1):
            d, col = {}, {}
            for dd in range(j):
                col[('q', dd)] = I_
            for dd in range(j, B + 1):
                for s in S:
                    col[('q', dd, s)] = I_
            col['s0'], col['s1'], col['sb'] = BC[0], BC[1], BAD
            for v in col:
                d[v] = {}
            for dd in range(j):
                for s in S:
                    d[('q', dd)][('s', s)] = ('q', dd + 1) if dd + 1 < j else ('q', j, s)
            for dd in range(j, B):
                for s in S:
                    for s2 in S:
                        d[('q', dd, s)][('s', s2)] = ('q', dd + 1, s)
            for i in range(b * (j - 1) + 1, b * j + 1):
                iota = i - b * (j - 1)
                for dd in range(j):
                    d[('q', dd)][('?', i)] = 'sb'
                for dd in range(j, B + 1):
                    for s in S:
                        d[('q', dd, s)][('?', i)] = 's0' if bit(s, iota, b) == 0 else 's1'
            comps[('Q', j)] = {'init': ('q', 0), 'delta': d, 'col': col}

        K = self.skeleton()
        comps['K'] = K
        # monitors
        for kind in ('h', 'v'):
            for e in self.events(kind):
                comps[('W', kind, e)] = self.monitor(K, kind, e)
        return comps

    def skeleton(self):
        B, S, T = self.B, self.S, self.T
        d, col = {}, {}
        for dd in range(B + 1):
            for z in (0, 1):
                col[('k', dd, z)] = I_
        col[('lam', 0)] = TILE; col[('lam', 1)] = TILE
        col['nu0bad'] = BAD; col['nu0ok'] = ALL
        for dd in range(1, B + 1):
            col[('nu', dd)] = ALL
        col['theta'] = ALL; col['mu'] = ALL; col['zeta'] = BAD
        for v in col:
            d[v] = {}
        for dd in range(B):
            for z in (0, 1):
                for s in S:
                    d[('k', dd, z)][('s', s)] = ('k', dd + 1, int(z and s == 0))
        for z in (0, 1):
            d[('k', B, z)][('#',)] = ('lam', z)
        for a in T:
            d[('lam', 0)][('t', a)] = 'nu0ok'
            d[('lam', 1)][('t', a)] = 'nu0ok' if a == self.t0 else 'nu0bad'
        for s in S:
            d['nu0ok'][('s', s)] = ('nu', 1)
            d['nu0bad'][('s', s)] = ('nu', 1)
            for dd in range(1, B):
                d[('nu', dd)][('s', s)] = ('nu', dd + 1)
        d[('nu', B)][('#',)] = 'theta'
        for a in T:
            d['theta'][('t', a)] = 'mu'
        d['mu'][('h',)] = 'zeta'; d['mu'][('v',)] = 'zeta'
        return {'init': ('k', 0, 1), 'delta': d, 'col': col}

    def events(self, kind):
        beta = self.beta
        if kind == 'h':
            ev = [('Diff', j) for j in range(beta + 1, 2 * beta + 1)]
            ev += [('IncX', j) for j in range(1, beta + 1)]
            ev += [('OnesX',), ('Toph',)]
        else:
            ev = [('Diff', j) for j in range(1, beta + 1)]
            ev += [('IncY', j) for j in range(1, beta + 1)]
            ev += [('OnesY',), ('Topv',)]
        return ev

    # memory update.  pos = ('u', j) reading block j of the first address,
    # ('up', j) block j of the second, ('a',) first tile, ('ap',) second tile.
    def mem_init(self, e):
        k = e[0]
        if k == 'Diff': return ('*',)
        if k in ('OnesX', 'OnesY'): return (1,)
        if k in ('IncX', 'IncY'): return ('*', 1)
        if k in ('Toph', 'Topv'): return ('*',)

    def mem_step(self, e, m, pos, sym):
        k, beta, top, b = e[0], self.beta, self.top, self.b
        if k == 'Diff':
            j = e[1]
            if pos == ('u', j): return (sym,)
            if pos == ('up', j): return ('res', int(sym != m[0]))
            return m
        if k in ('OnesX', 'OnesY'):
            lo, hi = (1, beta) if k == 'OnesX' else (beta + 1, 2 * beta)
            if pos[0] == 'u' and lo <= pos[1] <= hi:
                return (int(m[0] and sym == top),)
            return m
        if k in ('IncX', 'IncY'):
            off = 0 if k == 'IncX' else beta
            j = e[1] + off
            hi = beta + off
            if pos == ('u', j): return (sym, m[1])
            if pos[0] == 'u' and j < pos[1] <= hi: return (m[0], int(m[1] and sym == top))
            if pos == ('up', j):
                return ('res', int(sym != (m[0] + m[1]) % (2 ** b)))
            return m
        if k in ('Toph', 'Topv'):
            R = self.Rh if k == 'Toph' else self.Rv
            if pos == ('a',): return (sym,)
            if pos == ('ap',): return ('res', int((m[0], sym) in R))
            return m

    def mem_final(self, e, m):
        if e[0] in ('OnesX', 'OnesY'):
            return m == (1,)
        return m == ('res', 1)

    def monitor(self, K, kind, e):
        """product of K with the memory of event e (built by exploration)."""
        d, col = {}, {}
        init = (K['init'], self.mem_init(e))
        stack = [init]
        col[init] = K['col'][K['init']]
        d[init] = {}
        final = ('omega',)
        while stack:
            v = stack.pop()
            kv, m = v
            for y, kw in K['delta'][kv].items():
                if kw == 'zeta':
                    if y == (kind,) and self.mem_final(e, m):
                        if final not in col:
                            col[final] = ALL; d[final] = {}
                        d[v][y] = final
                    continue
                # position of the symbol read
                if kv[0] == 'k':
                    pos, sym = (('u', kv[1] + 1), y[1]) if y[0] == 's' else (('sep',), None)
                elif kv[0] == 'lam':
                    pos, sym = ('a',), y[1]
                elif kv in ('nu0ok', 'nu0bad'):
                    pos, sym = ('up', 1), y[1]
                elif kv[0] == 'nu':
                    pos, sym = ('up', kv[1] + 1), y[1] if y[0] == 's' else None
                    if y[0] != 's': pos = ('sep',)
                elif kv == 'theta':
                    pos, sym = ('ap',), y[1]
                else:
                    pos, sym = ('other',), None
                m2 = self.mem_step(e, m, pos, sym) if sym is not None else m
                w = (kw, m2)
                if w not in col:
                    col[w] = K['col'][kw]; d[w] = {}; stack.append(w)
                d[v][y] = w
        return {'init': init, 'delta': d, 'col': col}

    def k0(self):
        return sum((2 ** self.b) ** dd for dd in range(self.B + 1)) + len(self.T) + 3


def to_filter(comps):
    """flatten components into a single filter: V, V0, delta(v)->{y: set of v'}, col."""
    V0, delta, col = [], {}, {}
    for name, c in comps.items():
        V0.append((name, c['init']))
        for v, cl in c['col'].items():
            col[(name, v)] = cl
            delta[(name, v)] = {y: {(name, w)} for y, w in c['delta'][v].items()}
    return V0, delta, col


def explore(V0, delta, col, maxlen=10 ** 9):
    """enumerate L_I(F) of an acyclic filter, with V_F(s) and C(F,s)."""
    out = {}
    stack = [((), frozenset(V0))]
    while stack:
        s, X = stack.pop()
        out[s] = X
        succ = {}
        for v in X:
            for y, ws in delta[v].items():
                succ.setdefault(y, set()).update(ws)
        for y, W in succ.items():
            stack.append((s + (y,), frozenset(W)))
    return out


def output(X, col):
    r = set()
    for v in X:
        r |= col[v]
    return frozenset(r)
