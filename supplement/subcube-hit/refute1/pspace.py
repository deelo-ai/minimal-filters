"""Refuter-1, own code. PSPACE-hardness of SSO-PFDM-DEC with binary k via DFA intersection.
Filter F(D_1..D_r, n). min(F) in [T*Npost, T*Npost + #phase1cells + 2], Npost = 2^r-1+[cap nonempty]."""
import itertools, random, sys, os
TWO = os.environ.get('TWO') == '1'
from pysat.solvers import Cadical153 as Solver
from pysat.card import CardEnc, EncType

def build(dfas, n, sigma):
    # dfas: list of (nstates, delta dict (q,a)->q, init, acc set)
    r = len(dfas); d = {}; col = {}
    def add(u, y, v): d.setdefault((u, y), set()).add(v)
    V0 = set()
    for i, (ns, de, s0, acc) in enumerate(dfas):
        V0.add(('P', i, s0))
        for q in range(ns):
            col[('P', i, q)] = 'g'
            for a in sigma: add(('P', i, q), ('s', a), ('P', i, de[(q, a)]))
            add(('P', i, q), '$', ('C', i, 'f' if q in acc else 'n', 0))
            if i == 0: add(('P', i, q), '$', ('L', 0))
    for e in range(n + 1):
        col[('L', e)] = 'g'
        for i in range(r):
            for x in 'fn':
                v = ('C', i, x, e); col[v] = 'g'
                add(v, ('t', i), 'o1' if x == 'f' else 'o0')
                if e < n:
                    for c in '01': add(v, ('b', c), ('C', i, x, e + 1))
        add(('L', e), 'K', 'o0')
        for e2 in range(n + 1): add(('L', e), ('k', e2), 'o1' if e2 == e else 'o0')
        if e < n:
            for c in '01':
                add(('L', e), ('b', c), ('L', e + 1)); add(('L', e), ('b', c), ('R', e + 1, e + 1, c))
        for j in range(1, e + 1):
            for c in '01':
                v = ('R', e, j, c); col[v] = 'g'
                add(v, ('r', j), 'o1' if c == '1' else 'o0')
                if e < n:
                    for c2 in '01': add(v, ('b', c2), ('R', e + 1, j, c))
    # depth-0 letters g_j, d_j
    for j in range(r):
        for i in range(r):
            for x in 'fn':
                v = ('C', i, x, 0)
                add(v, ('g', j), ('C', i, 'n' if i == j else 'f', 0))
                add(v, ('d', j), ('C', i, 'n' if i == j else x, 0))
        add(('L', 0), ('g', j), ('L', 0)); add(('L', 0), ('d', j), ('L', 0))
    col['o0'] = 'g' if TWO else 'b0'; col['o1'] = 'b1'
    Y = sorted({y for (_, y) in d}, key=str)
    return d, col, frozenset(V0), Y

def det(d, V0, Y):
    order = [V0]; idx = {V0: 0}; tr = {}
    i = 0
    while i < len(order):
        S = order[i]
        for y in Y:
            T = frozenset(v for u in S for v in d.get((u, y), ()))
            if T:
                if T not in idx: idx[T] = len(order); order.append(T)
                tr[(i, y)] = idx[T]
        i += 1
    return order, tr

def distinguish(order, tr, col, Y):
    m = len(order); out = []
    for S in order:
        cs = {col[v] for v in S}; assert len(cs) == 1, 'not SSO'; out.append(cs.pop())
    inc = set((a, b) for a in range(m) for b in range(m) if out[a] != out[b])
    pred = {}
    for (a, y), b in tr.items(): pred.setdefault((b, y), []).append(a)
    st = list(inc)
    while st:
        a, b = st.pop()
        for y in Y:
            for a2 in pred.get((a, y), []):
                for b2 in pred.get((b, y), []):
                    if (a2, b2) not in inc: inc.add((a2, b2)); st.append((a2, b2))
    return inc, out

def dfa_sat(order, tr, out, Y, k):
    # k-state deterministic (partial) filter output-simulating: reach vars x[c][q]
    m = len(order); top = [0]
    def nv(): top[0] += 1; return top[0]
    x = [[nv() for q in range(k)] for c in range(m)]
    t = {(q, y, p): nv() for q in range(k) for y in Y for p in range(k)}
    cols = sorted(set(out)); o = {(q, c): nv() for q in range(k) for c in cols}
    cl = [[x[0][0]]]
    for q in range(k):
        cl.append([o[(q, c)] for c in cols])
        for c1, c2 in itertools.combinations(cols, 2): cl.append([-o[(q, c1)], -o[(q, c2)]])
        for y in Y:
            for p1, p2 in itertools.combinations(range(k), 2): cl.append([-t[(q, y, p1)], -t[(q, y, p2)]])
    for c in range(m):
        for q in range(k):
            cl.append([-x[c][q], o[(q, out[c])]])
            for y in Y:
                if (c, y) in tr:
                    c2 = tr[(c, y)]
                    cl.append([-x[c][q]] + [t[(q, y, p)] for p in range(k)])
                    for p in range(k): cl.append([-x[c][q], -t[(q, y, p)], x[c2][p]])
    s = Solver(bootstrap_with=cl); r = s.solve(); s.delete(); return r

def rand_dfa(ns, sigma, rng):
    de = {(q, a): rng.randrange(ns) for q in range(ns) for a in sigma}
    acc = {q for q in range(ns) if rng.random() < 0.7}
    return (ns, de, 0, acc)

def cap_nonempty(dfas, sigma):
    start = tuple(D[2] for D in dfas); seen = {start}; st = [start]
    while st:
        s = st.pop()
        if all(s[i] in dfas[i][3] for i in range(len(dfas))): return True
        for a in sigma:
            s2 = tuple(dfas[i][1][(s[i], a)] for i in range(len(dfas)))
            if s2 not in seen: seen.add(s2); st.append(s2)
    return False

def analyse(dfas, sigma, n, exact=False):
    d, col, V0, Y = build(dfas, n, sigma)
    order, tr = det(d, V0, Y)
    if exact: inc, out = distinguish(order, tr, col, Y)
    else:
        out = []
        for S in order:
            cs = {col[v] for v in S}; assert len(cs) == 1, 'not SSO'; out.append(cs.pop())
        class OneLetter:  # (a,c) distinguished by a single letter: a valid (Bad-free) sufficient test
            def __contains__(self, pr):
                a, c = pr
                for y in Y:
                    if (a, y) in tr and (c, y) in tr and out[tr[(a, y)]] != out[tr[(c, y)]]: return True
                return False
        inc = OneLetter()
    T = 2 ** (n + 1) - 1; r = len(dfas)
    b = cap_nonempty(dfas, sigma); Npost = 2 ** r - 1 + b
    depth = [i for i, S in enumerate(order) if any(v[0] == 'C' for v in S if isinstance(v, tuple))]
    p1 = [i for i, S in enumerate(order) if any(v[0] == 'P' for v in S if isinstance(v, tuple))]
    assert len(depth) == T * Npost, (len(depth), T, Npost)
    for a, c in itertools.combinations(depth, 2): assert (a, c) in inc   # pairwise distinguishable
    ub = len(order)
    assert ub <= T * Npost + len(p1) + 2
    res = dict(r=r, b=b, T=T, Npost=Npost, lb=T * Npost, ub=ub, nV=len(col), p1=len(p1))
    if exact:
        k = T * Npost
        while not dfa_sat(order, tr, out, Y, k): k += 1
        res['min'] = k
        assert dfa_sat(order, tr, out, Y, k)
    return res

if __name__ == '__main__':
    mode = sys.argv[1]
    rng = random.Random(int(sys.argv[2]))
    sigma = 'ab'
    if mode == 'gap':   # full-size regime T > (#phase1 cells)+2: threshold decides emptiness
        cnt = {True: 0, False: 0}
        for it in range(int(sys.argv[3])):
            r = rng.choice([2, 3]); dfas = [rand_dfa(rng.choice([2, 3]), sigma, rng) for _ in range(r)]
            M = 1
            for D in dfas: M *= D[0]
            n = 0
            while 2 ** (n + 1) - 1 <= M + 2: n += 1
            res = analyse(dfas, sigma, n)
            k = res['T'] * 2 ** r - 1
            # decision: min<=k ?  lb>k  => NO ; ub<=k => YES
            if res['lb'] > k: dec = False
            elif res['ub'] <= k: dec = True
            else: raise SystemExit('undecided %r' % res)
            assert dec == (not res['b']), res
            cnt[res['b']] += 1
        print('gap regime verified: instances with nonempty intersection', cnt[True], 'empty', cnt[False],
              '; min<=T*2^r-1 iff intersection empty, in every case')
    else:
        for it in range(int(sys.argv[3])):
            dfas = [rand_dfa(2, sigma, rng) for _ in range(2)]
            res = analyse(dfas, sigma, int(sys.argv[4]), exact=True)
            print(res)
