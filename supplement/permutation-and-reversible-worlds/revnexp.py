"""Theorem B construction: SUBCUBE-HIT (DFA-presented) -> reversible, alias-free, directional beam
world W(M, n').  Written from scratch for track 'reversible'.

Family F subset {0,1,*}^m given by a layered DFA M (states are (layer, id)).
Letters: P(a,s) (a in '01*', s an M-state), '#', 'r0','r1', 'q1..qm', 'p1..pn' (register queries rho_j),
'k0..kn' (depth queries kappa_e), 'K'; every letter x has an inverse '~x'.
Tokens (one dock each): lam, bit(i,b), reg(j,c).
"""
import itertools, random

SYM = '01*'


class LayeredDFA:
    def __init__(self, m, layers, delta, start, accept):
        self.m = m              # word length
        self.layers = layers    # list of lists of state ids per layer 0..m
        self.delta = delta      # dict (state, a) -> state ; states are tuples (t, id)
        self.start = start
        self.accept = accept    # set of layer-m states

    def lang(self):
        out = []
        for w in itertools.product(SYM, repeat=self.m):
            s = self.start
            ok = True
            for a in w:
                s = self.delta.get((s, a))
                if s is None:
                    ok = False; break
            if ok and s in self.accept:
                out.append(''.join(w))
        return out


def min_dfa_of(family, m):
    """Minimal layered DFA (partial, trimmed) of a finite family of length-m words."""
    fam = set(family)
    # state at layer t = residual language {u : prefix+u in fam}, as frozenset; trimmed (nonempty)
    layers = [[] for _ in range(m + 1)]
    ids = [dict() for _ in range(m + 1)]
    delta = {}
    def res(prefix):
        t = len(prefix)
        return frozenset(w[t:] for w in fam if w.startswith(prefix))
    start_res = res('')
    if not start_res:
        return None
    frontier = {start_res: ''}
    ids[0][start_res] = (0, 0); layers[0].append((0, 0))
    for t in range(m):
        nf = {}
        for R, pre in frontier.items():
            s = ids[t][R]
            for a in SYM:
                R2 = frozenset(u[1:] for u in R if u[0] == a)
                if not R2:
                    continue
                if R2 not in ids[t + 1]:
                    ids[t + 1][R2] = (t + 1, len(layers[t + 1])); layers[t + 1].append(ids[t + 1][R2])
                    nf[R2] = pre + a
                delta[(s, a)] = ids[t + 1][R2]
        frontier = nf
    accept = set(layers[m])
    return LayeredDFA(m, layers, delta, (0, 0), accept)


def inv(x):
    return x[1:] if x.startswith('~') else '~' + x


def build_world(M, n):
    """Return dict with vertices, V0, colours, delta (letter -> partial map), letters, meta."""
    m = M.m
    allstates = [s for L in M.layers for s in L]
    Plet = {}  # (a, s) -> letter name
    for s in allstates:
        if s[0] < m:
            for a in SYM:
                Plet[(a, s)] = 'P%s_%d_%d' % (a, s[0], s[1])
    fwd = list(Plet.values()) + ['#', 'r0', 'r1', 'K'] + ['q%d' % i for i in range(1, m + 1)] + \
        ['p%d' % j for j in range(1, n + 1)] + ['k%d' % e for e in range(n + 1)]
    letters = fwd + [inv(x) for x in fwd]
    V = []
    vid = {}
    col = []
    def vx(name, c='g'):
        vid[name] = len(V); V.append(name); col.append(frozenset([c])); return vid[name]
    edges = []  # (u, letter, v)
    V0 = []
    # --- lam ---
    for t in range(m + 1):
        vx(('lam', 'p', t))
    for e in range(n + 1):
        vx(('lam', 't', e))
    V0.append(vid[('lam', 'p', 0)])
    for (a, s), L in Plet.items():
        t = s[0]
        edges.append((vid[('lam', 'p', t)], L, vid[('lam', 'p', t + 1)]))
    edges.append((vid[('lam', 'p', m)], '#', vid[('lam', 't', 0)]))
    for e in range(n):
        for c in '01':
            edges.append((vid[('lam', 't', e)], 'r' + c, vid[('lam', 't', e + 1)]))
    for t in range(m + 1):
        sk = vx(('lam', 'sinkK', 'p', t), 1)
        edges.append((vid[('lam', 'p', t)], 'K', sk))
    for e in range(n + 1):
        sk = vx(('lam', 'sinkK', 't', e), 0)
        edges.append((vid[('lam', 't', e)], 'K', sk))
        for e2 in range(n + 1):
            sk = vx(('lam', 'sinkk', e, e2), 1 if e == e2 else 0)
            edges.append((vid[('lam', 't', e)], 'k%d' % e2, sk))
    # --- bit tokens ---
    for i in range(1, m + 1):
        for b in (0, 1):
            tag = ('bit', i, b)
            for s in allstates:
                vx(tag + ('p', s))
            for s in M.accept:
                for e in range(n + 1):
                    vx(tag + ('t', e, s))
            V0.append(vid[tag + ('p', M.start)])
            for (s, a), s2 in M.delta.items():
                t = s[0]
                if t == i - 1 and a != str(b):
                    continue
                edges.append((vid[tag + ('p', s)], Plet[(a, s)], vid[tag + ('p', s2)]))
            for s in M.accept:
                edges.append((vid[tag + ('p', s)], '#', vid[tag + ('t', 0, s)]))
                for e in range(n):
                    for c in '01':
                        edges.append((vid[tag + ('t', e, s)], 'r' + c, vid[tag + ('t', e + 1, s)]))
                for e in range(n + 1):
                    sk = vx(tag + ('sink', e, s), b)
                    edges.append((vid[tag + ('t', e, s)], 'q%d' % i, sk))
    # --- registers ---
    for j in range(1, n + 1):
        for c in (0, 1):
            tag = ('reg', j, c)
            for t in range(m + 1):
                vx(tag + ('p', t))
            for e in range(n + 1):
                vx(tag + ('t', e))
            V0.append(vid[tag + ('p', 0)])
            for (a, s), L in Plet.items():
                t = s[0]
                edges.append((vid[tag + ('p', t)], L, vid[tag + ('p', t + 1)]))
            edges.append((vid[tag + ('p', m)], '#', vid[tag + ('t', 0)]))
            for e in range(n):
                for cc in '01':
                    if e == j - 1 and cc != str(c):
                        continue
                    edges.append((vid[tag + ('t', e)], 'r' + cc, vid[tag + ('t', e + 1)]))
            for e in range(j, n + 1):
                sk = vx(tag + ('sink', e), c)
                edges.append((vid[tag + ('t', e)], 'p%d' % j, sk))
    delta = {x: {} for x in letters}
    for (u, L, v) in edges:
        assert u not in delta[L], ('nondeterministic', V[u], L)
        delta[L][u] = v
        assert v not in delta[inv(L)], ('not injective', V[v], L)
        delta[inv(L)][v] = u
    return dict(V=V, vid=vid, col=col, V0=V0, delta=delta, letters=letters, Plet=Plet, m=m, n=n, M=M)


def hits(sig, pat):
    return all(p == '*' or int(p) == x for p, x in zip(pat, sig))


def min_hitting(fam, m):
    pts = list(itertools.product((0, 1), repeat=m))
    for h in range(1, len(pts) + 1):
        for S in itertools.combinations(pts, h):
            if all(any(hits(s, p) for s in S) for p in fam):
                return h, list(S)
    return None, None


def build_D(W, Sigma):
    """The explicit simulator of the upper bound. Returns (Dtrans, Dout, q0, states list)."""
    M = W['M']; m = W['m']; n = W['n']
    Plet = W['Plet']
    letinfo = {}
    for (a, s), L in Plet.items():
        letinfo[L] = ('P', a, s)
        letinfo[inv(L)] = ('Pi', a, s)
    sig0 = Sigma[0]

    def choice(cfg):
        for s in Sigma:
            if all((not cfg[i]) or (s[i] in cfg[i]) for i in range(m)):
                return s
        raise AssertionError('no sigma hits cfg %r' % (cfg,))

    U = ('U',)

    def step(X, z):
        kind = X[0]
        li = letinfo.get(z)
        if kind == 'T':
            _, t, cfg, s = X
            if li and li[0] == 'P':
                _, a, s1 = li
                if s1[0] != t or t >= m:
                    return U
                cfg = list(cfg)
                cfg[t] = cfg[t] & (frozenset([int(a)]) if a != '*' else frozenset())
                s2 = M.delta.get((s, a)) if (s is not None and s == s1) else None
                if s2 is None:
                    cfg = [frozenset()] * m
                return ('T', t + 1, tuple(cfg), s2)
            if li and li[0] == 'Pi':
                _, a, s1 = li
                if s1[0] != t - 1 or t < 1:
                    return U
                cfg = list(cfg)
                cfg[t - 1] = cfg[t - 1] & (frozenset([int(a)]) if a != '*' else frozenset())
                s2 = s1 if (s is not None and M.delta.get((s1, a)) == s) else None
                if s2 is None:
                    cfg = [frozenset()] * m
                return ('T', t - 1, tuple(cfg), s2)
            if z == '#':
                if t != m:
                    return U
                if s is not None and s in M.accept:
                    return ('S', choice(cfg), 't', 0, ())
                return ('S', sig0, 't', 0, ())
            if z == 'K':
                return ('Kp', t)
            return U
        if kind == 'S':
            sig = X[1]
            if X[2] == 'p':
                t = X[3]
                if li and li[0] == 'P':
                    return ('S', sig, 'p', t + 1) if (li[2][0] == t and t < m) else U
                if li and li[0] == 'Pi':
                    return ('S', sig, 'p', t - 1) if (li[2][0] == t - 1 and t >= 1) else U
                if z == '#':
                    return ('S', sig, 't', 0, ()) if t == m else U
                if z == 'K':
                    return ('Kp', t)
                return U
            _, _, _, e, v = X
            if z in ('r0', 'r1'):
                return ('S', sig, 't', e + 1, v + (int(z[1]),)) if e < n else U
            if z in ('~r0', '~r1'):
                return ('S', sig, 't', e - 1, v[:-1]) if e >= 1 else U
            if z == '~#':
                return ('S', sig, 'p', m) if e == 0 else U
            if z.startswith('q'):
                i = int(z[1:]); return ('q', i, sig[i - 1])
            if z.startswith('p'):
                j = int(z[1:]); return ('rho', j, v[j - 1]) if j <= e else U
            if z.startswith('k'):
                e2 = int(z[1:]); return ('kap', e, int(e2 == e))
            if z == 'K':
                return ('Kt', e)
            return U
        if kind == 'Kp':
            return ('H', 'p', X[1]) if z == '~K' else U
        if kind == 'Kt':
            return ('H', 't', X[1]) if z == '~K' else U
        if kind == 'kap':
            return ('H', 't', X[1]) if (z.startswith('~k')) else U
        if kind == 'q':
            return ('F', X[1], X[2]) if z == '~q%d' % X[1] else U
        if kind == 'rho':
            return ('G', X[1], X[2]) if z == '~p%d' % X[1] else U
        if kind == 'H':
            _, ph, x = X
            if ph == 'p':
                t = x
                if li and li[0] == 'P':
                    return ('H', 'p', t + 1) if (li[2][0] == t and t < m) else U
                if li and li[0] == 'Pi':
                    return ('H', 'p', t - 1) if (li[2][0] == t - 1 and t >= 1) else U
                if z == '#':
                    return ('H', 't', 0) if t == m else U
                if z == 'K':
                    return ('Kp', t)
                return U
            e = x
            if z in ('r0', 'r1'):
                return ('H', 't', e + 1) if e < n else U
            if z in ('~r0', '~r1'):
                return ('H', 't', e - 1) if e >= 1 else U
            if z == '~#':
                return ('H', 'p', m) if e == 0 else U
            if z == 'K':
                return ('Kt', e)
            if z.startswith('k'):
                return ('kap', e, int(int(z[1:]) == e))
            return U
        if kind == 'F':
            return ('q', X[1], X[2]) if z == 'q%d' % X[1] else X
        if kind == 'G':
            return ('rho', X[1], X[2]) if z == 'p%d' % X[1] else X
        if kind == 'U':
            return U
        raise ValueError(X)

    def out(X):
        k = X[0]
        if k == 'Kp':
            return 1
        if k == 'Kt':
            return 0
        if k in ('kap', 'q', 'rho'):
            return X[2]
        return 'g'

    x0 = ('T', 0, tuple([frozenset([0, 1])] * m), M.start)
    states = [x0]; idx = {x0: 0}
    trans = []
    k = 0
    while k < len(states):
        X = states[k]
        row = {}
        for z in W['letters']:
            Y = step(X, z)
            if Y not in idx:
                idx[Y] = len(states); states.append(Y)
            row[z] = idx[Y]
        trans.append(row)
        k += 1
    outs = [out(X) for X in states]
    return trans, outs, 0, states


def random_family(rng, m):
    allp = [''.join(w) for w in itertools.product(SYM, repeat=m)]
    k = rng.randint(1, min(len(allp), 6))
    return sorted(rng.sample(allp, k))


def undirected(W):
    """Undirected version: forward letter x on an edge leaving a vertex of time tau becomes the
    undirected label x^(tau mod 2) (crossing either way reads it).  Every token is layered by
    time = #forward - #backward letters, so all alive tokens share the time |w| mod 2."""
    V = W['V']; delta = W['delta']
    fwd = [z for z in W['letters'] if not z.startswith('~')]
    m = W['m']
    def ttime(name):
        if name[0] == 'lam':
            if name[1] == 'p': return name[2]
            if name[1] == 't': return m + 1 + name[2]
            if name[1] == 'sinkK': return (name[3] if name[2] == 'p' else m + 1 + name[3]) + 1
            if name[1] == 'sinkk': return m + 2 + name[2]
        if name[0] == 'bit':
            r = name[3:]
            if r[0] == 'p': return r[1][0]
            if r[0] == 't': return m + 1 + r[1]
            if r[0] == 'sink': return m + 2 + r[1]
        if name[0] == 'reg':
            r = name[3:]
            if r[0] == 'p': return r[1]
            if r[0] == 't': return m + 1 + r[1]
            if r[0] == 'sink': return m + 2 + r[1]
        raise ValueError(name)
    tau = {v: ttime(V[v]) for v in range(len(V))}
    for z in fwd:
        for u, v in delta[z].items():
            assert tau[v] == tau[u] + 1, ('not layered', V[u], z, V[v])
    letters = [z + '^%d' % p for z in fwd for p in (0, 1)]
    d2 = {x: {} for x in letters}
    for z in fwd:
        for u, v in delta[z].items():
            x = z + '^%d' % (tau[u] % 2)
            assert u not in d2[x] and v not in d2[x]
            d2[x][u] = v; d2[x][v] = u
    W2 = dict(W); W2['delta'] = d2; W2['letters'] = letters; W2['tau'] = tau
    return W2


def parity_product(Dt, Do, q0, letters_und):
    """D' reads x^p: forward x if p == |w| mod 2 else backward ~x.  States (q, parity), reachable part."""
    start = (q0, 0)
    states = [start]; idx = {start: 0}; trans = []
    k = 0
    while k < len(states):
        q, par = states[k]
        row = {}
        for x in letters_und:
            z, p = x.rsplit('^', 1)
            p = int(p)
            zz = z if p == par else inv(z)
            Y = (Dt[q][zz], 1 - par)
            if Y not in idx:
                idx[Y] = len(states); states.append(Y)
            row[x] = idx[Y]
        trans.append(row)
        k += 1
    return trans, [Do[q] for (q, _) in states], 0, states


def add_parity_queries(W2):
    """Undirected world: at every non-sink vertex of lam add two pendant sinks reached by the
    labels par^0 / par^1; the sink of par^p has colour 1 iff p = time parity of the vertex."""
    V = list(W2['V']); col = list(W2['col']); d2 = {x: dict(d) for x, d in W2['delta'].items()}
    d2['par^0'] = {}; d2['par^1'] = {}
    tau = dict(W2['tau'])
    for v, name in enumerate(W2['V']):
        if name[0] == 'lam' and name[1] in ('p', 't'):
            for p in (0, 1):
                s = len(V); V.append(('lam', 'par', v, p)); col.append(frozenset([1 if p == tau[v] % 2 else 0]))
                d2['par^%d' % p][v] = s; d2['par^%d' % p][s] = v
    W3 = dict(W2); W3['V'] = V; W3['col'] = col; W3['delta'] = d2
    W3['letters'] = W2['letters'] + ['par^0', 'par^1']
    return W3


def parity_product_par(Dt, Do, q0, Dstates, W3):
    """Undirected simulator: (D-state, parity); par^p queries answered from the lam-position
    that D tracks (tracker, sigma-world, H states)."""
    lamstates = set(i for i, X in enumerate(Dstates) if X[0] in ('T', 'S', 'H'))
    def lampos(X):
        if X[0] == 'T': return ('p', X[1])
        if X[0] == 'S': return ('p', X[3]) if X[2] == 'p' else ('t', X[3])
        if X[0] == 'H': return (X[1], X[2])
    idxD = {X: i for i, X in enumerate(Dstates)}
    start = ('d', q0, 0)
    states = [start]; idx = {start: 0}; trans = []; outs = []
    k = 0
    while k < len(states):
        S = states[k]; row = {}
        if S[0] == 'd':
            _, q, par = S
            outs.append(Do[q])
            for x in W3['letters']:
                z, p = x.rsplit('^', 1); p = int(p)
                if z == 'par':
                    if q in lamstates:
                        Y = ('ps', lampos(Dstates[q]), p, par)
                    else:
                        Y = ('d', idxD[('U',)], 1 - par)
                else:
                    zz = z if p == par else inv(z)
                    Y = ('d', Dt[q][zz], 1 - par)
                if Y not in idx: idx[Y] = len(states); states.append(Y)
                row[x] = idx[Y]
        else:
            _, pos, p, par = S
            outs.append(1 if p == par else 0)
            for x in W3['letters']:
                if x == 'par^%d' % p:
                    Y = ('d', idxD[('H',) + pos], par)
                else:
                    Y = ('d', idxD[('U',)], 0)
                if Y not in idx: idx[Y] = len(states); states.append(Y)
                row[x] = idx[Y]
        trans.append(row); k += 1
    return trans, outs, 0, states
