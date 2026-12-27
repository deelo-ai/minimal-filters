# Independent brute-force/SAT check of min(Bin G) = (n+1) min(G) + 1 (union semantics, R1 reading).
import random, itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def subsets_spec(V0, tau, col, Y):
    # tau: dict (v,y) -> set of w; col: v -> frozenset colours
    start = frozenset(V0)
    if not start: return None
    seen = {start: 0}; order = [start]; trans = {}
    i = 0
    while i < len(order):
        S = order[i]; i += 1
        for y in Y:
            T = frozenset(w for v in S for w in tau.get((v, y), ()))
            if T:
                if T not in seen: seen[T] = len(order); order.append(T)
                trans[(seen[S], y)] = seen[T]
    outs = [frozenset().union(*[col[v] for v in S]) for S in order]
    return order, trans, outs

def sat_k(spec, Y, Cs, k):
    order, trans, outs = spec
    ns = len(order); cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    d = {(q, y, r): nv() for q in range(k) for y in Y for r in range(k)}
    R = {(q, s): nv() for q in range(k) for s in range(ns)}
    cv = {(q, c): nv() for q in range(k) for c in Cs}
    cl = [[R[(0, 0)]]]
    for q in range(k):
        for y in Y:
            for r1 in range(k):
                for r2 in range(r1 + 1, k): cl.append([-d[(q, y, r1)], -d[(q, y, r2)]])
        cl.append([cv[(q, c)] for c in Cs])
        for s in range(ns):
            for c in Cs:
                if c not in outs[s]: cl.append([-R[(q, s)], -cv[(q, c)]])
            for y in Y:
                if (s, y) in trans:
                    t = trans[(s, y)]
                    cl.append([-R[(q, s)]] + [d[(q, y, r)] for r in range(k)])
                    for r in range(k): cl.append([-R[(q, s)], -d[(q, y, r)], R[(r, t)]])
    with Cadical153(bootstrap_with=cl) as S:
        return S.solve()

def minstates(V0, tau, col, Y, Cs):
    spec = subsets_spec(V0, tau, col, Y)
    k = 1
    while not sat_k(spec, Y, Cs, k): k += 1
    return k

def binG(V, V0, tau, col, Y, e, n, g0, g1):
    # vertices ('v',v,i,j), 'X', "X'"
    B = ['a', 'b']; t = {}
    def add(u, x, w): t.setdefault((u, x), set()).add(w)
    inv = {e[y]: y for y in Y}
    for v in V:
        for i in (0, 1):
            for j in range(n + 1):
                u = ('v', v, i, j)
                if j <= n - 1: add(u, 'a', ('v', v, i, j + 1))
                else: add(u, 'a', 'X')
                if j <= n - 1 and j in inv:
                    for w in tau.get((v, inv[j]), ()): add(u, 'b', ('v', w, 0, 0))
                if i == 0 and j == n: add(u, 'b', ('v', v, 1, 0))
    add('X', 'a', "X'")
    c = {}
    for v in V:
        for i in (0, 1):
            for j in range(n + 1):
                c[('v', v, i, j)] = col[v] if j == 0 else frozenset([g0])
    c['X'] = c["X'"] = frozenset([g1])
    return [('v', v, 0, 0) for v in V0], t, c, B

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 60
bad = 0; hist = {}
for trial in range(trials):
    nV = random.randint(1, 3); nY = random.randint(1, 3); nC = random.randint(2, 4)
    V = list(range(nV)); Y = ['y%d' % i for i in range(nY)]; Cs = list(range(nC))
    V0 = random.sample(V, random.randint(1, nV))
    tau = {}
    for v in V:
        for y in Y:
            ws = [w for w in V if random.random() < 0.4]
            if ws: tau[(v, y)] = set(ws)
    col = {v: frozenset(random.sample(Cs, (1 if random.random() < 0.85 else 2))) for v in V}
    mG = minstates(V0, tau, col, Y, Cs)
    extra = random.choice([0, 0, 1])   # non-surjective injective enumeration (general Lean form)
    n = nY + extra
    slots = random.sample(range(n), nY); e = dict(zip(Y, slots))
    g0, g1 = random.sample(Cs, 2)
    B0, Bt, Bc, Balph = binG(V, V0, tau, col, Y, e, n, g0, g1)
    mB = minstates(B0, Bt, Bc, Balph, Cs)
    ok = (mB == (n + 1) * mG + 1)
    hist[mG] = hist.get(mG, 0) + 1; print(trial, nV, nY, n, mG, mB, ok, flush=True)
    if not ok:
        bad += 1; print('MISMATCH', trial, nV, nY, n, mG, mB, V0, tau, col, e, g0, g1)
print('trials', trials, 'mismatches', bad, 'min(G) histogram', sorted(hist.items()))
