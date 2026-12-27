"""Reductions used in param.md (all from scratch)."""
import itertools, random
from pfdm import mk


def sperner_codes(N):
    """N distinct subsets of [l], all of size floor(l/2) (an antichain), l minimal."""
    l = 2
    while True:
        w = l // 2
        fam = list(itertools.combinations(range(l), w))
        if len(fam) >= N:
            return l, [frozenset(s) for s in fam[:N]]
        l += 1


def col_filter(n, edges, single_output=False):
    """Compressed colouring filter (Theorem 4.1 / 4.2 of param.md).
    single_output=False:  root and bits coloured {1,2}; min = chi(G) (G with >=1 edge).
    single_output=True:   root {1}, bits {2}; min = chi(G)+1.
    Vertices: r, b0..b_{l-1}, P (colour 1), M (colour 2)."""
    l, code = sperner_codes(n)
    bits = ['b%d' % i for i in range(l)]
    V = ['r'] + bits + ['P', 'M']
    Y = ['a%d' % u for u in range(n)] + ['e%d' % j for j in range(len(edges))]
    tr = {}
    for u in range(n):
        tr[('r', 'a%d' % u)] = {bits[i] for i in code[u]}
    for j, (u, w) in enumerate(edges):
        A, W = code[u], code[w]
        y = 'e%d' % j
        for i in range(l):
            if i in A and i not in W:
                tr[(bits[i], y)] = {'P'}
            elif i in W and i not in A:
                tr[(bits[i], y)] = {'M'}
            elif i not in A and i not in W:
                tr[(bits[i], y)] = {'P', 'M'}
    if single_output:
        col = {'r': {1}, 'P': {1}, 'M': {2}}
        col.update({b: {2} for b in bits})
    else:
        col = {'r': {1, 2}, 'P': {1}, 'M': {2}}
        col.update({b: {1, 2} for b in bits})
    return mk(V, {'r'}, Y, tr, col)


def k1_filter(nvars, clauses):
    """3-CNF -> filter with min = 1 iff unsatisfiable (Theorem 5.2). Literals: +i / -i (1-based)."""
    V = ['g%d' % i for i in range(nvars + 1)] + ['beta', 'gam'] + ['c%d' % j for j in range(len(clauses))]
    Y = ['y%d_%d' % (i, b) for i in range(1, nvars + 1) for b in (0, 1)] + ['z']
    tr = {}
    for i in range(1, nvars + 1):
        tr[('g%d' % (i - 1), 'y%d_0' % i)] = {'g%d' % i}
        tr[('g%d' % (i - 1), 'y%d_1' % i)] = {'g%d' % i}
    tr[('g%d' % nvars, 'z')] = {'beta'}
    for j, cl in enumerate(clauses):
        c = 'c%d' % j
        for i in range(1, nvars + 1):
            for b in (0, 1):
                sat = (i in cl and b == 1) or (-i in cl and b == 0)
                if not sat:
                    tr[(c, 'y%d_%d' % (i, b))] = {c}
        tr[(c, 'z')] = {'gam'}
    col = {v: {'green'} for v in V}
    col['beta'] = {'blue'}
    V0 = {'g0'} | {'c%d' % j for j in range(len(clauses))}
    return mk(V, V0, Y, tr, col)


def sample_tree(pos, neg, alphabet=None):
    """Deterministic prefix-tree filter of a DFA-consistency sample: labelled nodes coloured
    {+} / {-}, unlabelled prefixes {+,-}."""
    pos, neg = set(pos), set(neg)
    assert not (pos & neg)
    nodes = {()}
    for w in pos | neg:
        for t in range(len(w) + 1):
            nodes.add(tuple(w[:t]))
    V = sorted(nodes, key=lambda t: (len(t), t))
    Y = sorted(set(a for w in nodes for a in w))
    tr = {}
    for w in nodes:
        if w:
            tr.setdefault((w[:-1], w[-1]), set()).add(w)
    col = {}
    for w in nodes:
        if w in pos:
            col[w] = {'+'}
        elif w in neg:
            col[w] = {'-'}
        else:
            col[w] = {'+', '-'}
    return mk(V, {()}, Y, tr, col)


def k2_sample(nvars, clauses):
    """3-CNF -> DFA-consistency sample with a 2-state consistent DFA iff satisfiable (Theorem 3.1)."""
    pos, neg = set(), set()
    pos.add(())                         # root labelled +  (state 1)
    neg.add(('z',))                     # f_z(1) = 0
    for i in range(1, nvars + 1):
        x, xb, yi = 'x%d' % i, 'n%d' % i, 'y%d' % i
        neg.add(('z', x)); neg.add(('z', xb))     # f_x(0) = f_xbar(0) = 0
        pos.add((x, yi)); neg.add((xb, yi))       # delta(x) != delta(xbar)
    for cl in clauses:
        # letter for the negation of literal L: L=+i -> n_i, L=-i -> x_i
        w = tuple(('n%d' % L) if L > 0 else ('x%d' % (-L)) for L in cl)
        neg.add(w)
    return pos, neg


def pad(F, newcol='fresh'):
    """Add a new root with a fresh colour: min increases by exactly 1 (Lemma 3.3)."""
    V = ['ROOT'] + F['V']
    tr = {k: set(s) for k, s in F['tr'].items()}
    tr[('ROOT', '#')] = set(F['V0'])
    col = dict(F['col'])
    col['ROOT'] = {newcol}
    return mk(V, {'ROOT'}, F['Y'] + ['#'], tr, col)


def low_intersection_family(N, w, l, t):
    """Greedy family of w-subsets of [l] with pairwise intersections < t (deterministic)."""
    fam = []
    for S in itertools.combinations(range(l), w):
        S = frozenset(S)
        if all(len(S & T) < t for T in fam):
            fam.append(S)
            if len(fam) == N:
                return fam
    return None


def is_cover_free(fam, r):
    for x in range(len(fam)):
        others = [j for j in range(len(fam)) if j != x]
        for D in itertools.combinations(others, min(r, len(others))):
            U = set()
            for j in D:
                U |= fam[j]
            if fam[x] <= U:
                return False
    return True


def compress(F, codes_by_bank):
    """Compression theorem (Theorem 2.1). F deterministic.  codes_by_bank: dict colour-set ->
    (l, dict vertex->frozenset of bit indices), r-cover-free inside each bank where r bounds the
    number of y-transitions per letter and bank.  Returns the compressed filter."""
    banks = sorted(codes_by_bank, key=lambda s: sorted(map(str, s)))
    bitname = lambda b, i: ('B', banks.index(b), i)
    V = ['J']
    col = {'J': set(F['C'])}
    code = {}
    for b in banks:
        l, cd = codes_by_bank[b]
        for i in range(l):
            V.append(bitname(b, i)); col[bitname(b, i)] = set(b)
        for v, S in cd.items():
            code[v] = {bitname(b, i) for i in S}
    tr = {}
    for y in F['Y']:
        tr[('J', y)] = {'J'}
    succ = {}
    for (v, y), S in F['tr'].items():
        if S:
            assert len(S) == 1
            succ[(v, y)] = next(iter(S))
    for y in F['Y']:
        for b in banks:
            l, cd = codes_by_bank[b]
            D = [v for v in cd if (v, y) in succ]
            for i in range(l):
                owners = [v for v in D if i in cd[v]]
                if not owners:
                    tr[(bitname(b, i), y)] = {'J'}
                elif len(owners) == 1:
                    tr[(bitname(b, i), y)] = set(code[succ[(owners[0], y)]])
                # shared bit: no transition
    (v0,) = tuple(F['V0'])
    return mk(V, code[v0], F['Y'], tr, col), code


def auto_compress(F, r, rng=None):
    """Build bank codes (pairwise-intersection < w/r greedy family) and compress."""
    banks = {}
    for v in F['V']:
        banks.setdefault(F['col'][v], []).append(v)
    codes = {}
    for b, vs in banks.items():
        N = len(vs)
        l = max(2, r + 1)
        while True:
            fam = None
            for w in range(1, l + 1):
                t = -(-w // r)  # need intersections < w/r  <=>  <= ceil(w/r)-1 when r does not divide.
                # condition |S&T| < w/r : use threshold t where |S&T| <= t-1 and (t-1)*r < w
                tt = (w - 1) // r + 1  # smallest integer >= w/r ... intersections must be <= (w-1)//r
                fam = low_intersection_family(N, w, l, (w - 1) // r + 1)
                if fam is not None:
                    break
            if fam is not None:
                break
            l += 1
        assert is_cover_free(fam, r) if N <= 9 else True
        codes[b] = (l, dict(zip(vs, fam)))
    return compress(F, codes)


def so3_tree(nvars, clauses):
    """Vertex-single-output deterministic tree, 2 colours, with min <= 3 iff the 3-CNF is
    satisfiable (Theorem 3.4).  Built from the k=2 sample: every sample-tree node gets colour '-';
    labels are replaced by relative constraints against the root via inequality gadgets."""
    pos, neg = k2_sample(nvars, clauses)
    nodes = {()}
    for w in pos | neg:
        for t in range(len(w) + 1):
            nodes.add(tuple(w[:t]))
    col = {w: {'-'} for w in nodes}
    cnt = [0]

    def gadget(s, t):            # forces state(s) != state(t)
        g = ('g', cnt[0]); cnt[0] += 1
        col[s + (g,)] = {'+'}
        col[t + (g,)] = {'-'}
    R = ()
    for s in sorted(nodes):
        if s == R:
            continue
        if s in neg:
            gadget(s, R)
        elif s in pos:
            h = ('h', cnt[0]); cnt[0] += 1
            w = (h,)
            col[w] = {'-'}
            gadget(s, w); gadget(R, w)
    V = sorted(col, key=lambda t: (len(t), str(t)))
    Y = sorted(set(a for w in V for a in w), key=str)
    tr = {}
    for w in V:
        if w:
            tr.setdefault((w[:-1], w[-1]), set()).add(w)
    return mk(V, {()}, Y, tr, col)
