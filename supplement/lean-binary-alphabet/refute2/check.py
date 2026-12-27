# Independent brute-force / SAT check of thm:B: min(Bin G) = (n+1) min(G) + 1
import random, sys, itertools
from pysat.solvers import Cadical153 as Solver

class Filt:
    def __init__(s, V, V0, Y, tau, c):  # tau: dict (v,y)->set of w ; c: v->frozenset
        s.V, s.V0, s.Y, s.tau, s.c = V, frozenset(V0), Y, tau, c
    def post(s, R, y):
        return frozenset(w for v in R for w in s.tau.get((v, y), ()))
    def out(s, R):
        return frozenset(o for v in R for o in s.c[v])

def reachsets(F):
    seen = {F.V0: 0}; order = [F.V0]; i = 0
    while i < len(order):
        R = order[i]; i += 1
        for y in F.Y:
            R2 = F.post(R, y)
            if R2 and R2 not in seen:
                seen[R2] = len(order); order.append(R2)
    return order, seen

def sim_exists(F, N, sets=None, budget=None):
    if not F.V0: return True
    order, idx = sets or reachsets(F)
    cols = sorted({o for R in order for o in F.out(R)}, key=repr)
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    Q = range(N)
    d = {(q, y, p): nv() for q in Q for y in F.Y for p in Q}
    r = {(q, i): nv() for q in Q for i in range(len(order))}
    col = {(q, o): nv() for q in Q for o in cols}
    S = Solver()
    S.add_clause([r[(0, 0)]])
    for q in Q:
        S.add_clause([col[(q, o)] for o in cols])
        for y in F.Y:
            for p1, p2 in itertools.combinations(Q, 2):
                S.add_clause([-d[(q, y, p1)], -d[(q, y, p2)]])
    for i, R in enumerate(order):
        outR = F.out(R)
        for q in Q:
            for o in cols:
                if o not in outR:
                    S.add_clause([-r[(q, i)], -col[(q, o)]])
            for y in F.Y:
                R2 = F.post(R, y)
                if not R2: continue
                j = idx[R2]
                S.add_clause([-r[(q, i)]] + [d[(q, y, p)] for p in Q])
                for p in Q:
                    S.add_clause([-r[(q, i)], -d[(q, y, p)], r[(p, j)]])
    if budget is None:
        res = S.solve()
    else:
        S.conf_budget(budget); res = S.solve_limited()
    S.delete(); return res

def minstates(F, lo=1, hi=None):
    sets = reachsets(F)
    N = lo
    while True:
        if sim_exists(F, N, sets): return N
        N += 1

def binG(F, e, n, g0, g1):
    # vertices: ('v',v,iota,j), 'X', "X'"
    V = [('v', v, i, j) for v in F.V for i in (0, 1) for j in range(n + 1)] + ['X', "X'"]
    tau = {}
    def add(u, x, w): tau.setdefault((u, x), set()).add(w)
    inv = {e[y]: y for y in F.Y}
    for v in F.V:
        for i in (0, 1):
            for j in range(n + 1):
                u = ('v', v, i, j)
                if j <= n - 1: add(u, 'a', ('v', v, i, j + 1))           # B1
                if j == n: add(u, 'a', 'X')                               # B2
                if j <= n - 1 and j in inv:                               # B3
                    for w in F.tau.get((v, inv[j]), ()): add(u, 'b', ('v', w, 0, 0))
                if i == 0 and j == n: add(u, 'b', ('v', v, 1, 0))         # B4
    add('X', 'a', "X'")
    c = {}
    for u in V:
        if u in ('X', "X'"): c[u] = frozenset([g1])
        else: c[u] = F.c[u[1]] if u[3] == 0 else frozenset([g0])
    return Filt(V, [('v', v, 0, 0) for v in F.V0], ['a', 'b'], tau, c)

def randG(rng, nv, ny, nc, p, multi):
    V = list(range(nv)); Y = list(range(ny)); C = list(range(nc))
    tau = {}
    for v in V:
        for y in Y:
            ws = {w for w in V if rng.random() < p}
            if ws: tau[(v, y)] = ws
    c = {v: frozenset(rng.sample(C, rng.randint(1, nc if multi else 1))) for v in V}
    V0 = rng.sample(V, rng.randint(1, min(2, nv)))
    return Filt(V, V0, Y, tau, c), C

if __name__ == '__main__':
    seed = int(sys.argv[1]); trials = int(sys.argv[2])
    rng = random.Random(seed)
    bad = 0; stats = {}
    for t in range(trials):
        nv = rng.randint(1, 4); ny = rng.randint(1, 3); nc = rng.randint(1, 3)
        F, C = randG(rng, nv, ny, nc, rng.choice([0.2, 0.35, 0.5]), rng.random() < 0.5)
        n = ny + (rng.randint(0, 1) if rng.random() < 0.3 else 0)   # sometimes non-surjective e
        perm = rng.sample(range(n), ny); e = {y: perm[y] for y in F.Y}
        # gamma0, gamma1: distinct, possibly colliding with G's colours
        g0, g1 = rng.sample(list(C) + ['g0', 'g1'], 2)
        k = minstates(F)
        B = binG(F, e, n, g0, g1)
        assert len(B.V) == 2 * (n + 1) * len(F.V) + 2
        exp = (n + 1) * k + 1
        ok = sim_exists(B, exp) and not sim_exists(B, exp - 1)
        stats[(n, k)] = stats.get((n, k), 0) + 1
        if not ok:
            bad += 1
            print('MISMATCH', t, nv, ny, n, k, minstates(B), F.V0, F.tau, F.c, e, g0, g1)
    print('seed', seed, 'trials', trials, 'mismatches', bad, 'by (n,k):', sorted(stats.items()))
