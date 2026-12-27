"""Independent refuter #3: own generator, own determinisation, own relational SAT
minimiser, own brute force; compares with lazymin.solve (full and time-limited)."""
import itertools, random, sys, time
from pysat.solvers import Solver
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import lazymin

def gen(rng):
    n = rng.randint(2, 14); A = rng.choice([1, 2, 2, 3]); NC = rng.choice([2, 3, 3, 4])
    pe = rng.choice([0.2, 0.4, 0.6]); pb = rng.choice([0.0, 0.2, 0.5])
    succ = [[0]*n for _ in range(A)]
    for a in range(A):
        for v in range(n):
            m = 0
            if rng.random() < pe:
                m |= 1 << rng.randrange(n)
                while rng.random() < pb: m |= 1 << rng.randrange(n)
            succ[a][v] = m
    col = []
    for v in range(n):
        r = rng.random()
        if r < 0.1: col.append((1 << NC) - 1)
        elif r < 0.4:
            m = 0
            while bin(m).count("1") < 2: m |= 1 << rng.randrange(NC)
            col.append(m)
        else: col.append(1 << rng.randrange(NC))
    init = 0
    for _ in range(rng.randint(1, 3)): init |= 1 << rng.randrange(n)
    return n, A, NC, succ, col, init

def post(succ, a, S):
    r = 0; i = 0
    while S:
        if S & 1: r |= succ[a][i]
        S >>= 1; i += 1
    return r
def C(col, S):
    r = 0; i = 0
    while S:
        if S & 1: r |= col[i]
        S >>= 1; i += 1
    return r

def det(inst):
    n, A, NC, succ, col, init = inst
    ids = {init: 0}; L = [init]; delta = []
    i = 0
    while i < len(L):
        row = []
        for a in range(A):
            t = post(succ, a, L[i])
            if t == 0: row.append(-1); continue
            if t not in ids: ids[t] = len(L); L.append(t)
            row.append(ids[t])
        delta.append(row); i += 1
    return L, delta, [C(col, S) for S in L]

def check(D, dfa_delta, out):
    """exact: BFS over (info state, dfa state) pairs."""
    L, delta, cm = D
    seen = {(0, 0)}; st = [(0, 0)]
    while st:
        d, q = st.pop()
        if not (cm[d] >> out[q]) & 1: return False
        for a, t in enumerate(delta[d]):
            if t < 0: continue
            p = (t, dfa_delta[q][a])
            if p not in seen: seen.add(p); st.append(p)
    return True

def sat_k(D, A, NC, k, budget=None):
    L, delta, cm = D; N = len(L)
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    y = {(q, a, p): nv() for q in range(k) for a in range(A) for p in range(k)}
    z = {(q, o): nv() for q in range(k) for o in range(NC)}
    r = {(d, q): nv() for d in range(N) for q in range(k)}
    cls = []
    for q in range(k):
        for a in range(A):
            cls.append([y[q, a, p] for p in range(k)])
            for p1 in range(k):
                for p2 in range(p1+1, k): cls.append([-y[q, a, p1], -y[q, a, p2]])
        cls.append([z[q, o] for o in range(NC)])
    cls.append([r[0, 0]])
    for d in range(N):
        for a, t in enumerate(delta[d]):
            if t < 0: continue
            for q in range(k):
                for p in range(k): cls.append([-r[d, q], -y[q, a, p], r[t, p]])
        for q in range(k):
            for o in range(NC):
                if not (cm[d] >> o) & 1: cls.append([-r[d, q], -z[q, o]])
    with Solver(name="cadical195", bootstrap_with=cls) as s:
        if budget is not None:
            s.conf_budget(budget); r = s.solve_limited()
            if r is None: raise TimeoutError
        else: r = s.solve()
        if not r: return None
        m = set(l for l in s.get_model() if l > 0)
        dd = [[next(p for p in range(k) if y[q, a, p] in m) for a in range(A)] for q in range(k)]
        out = [next(o for o in range(NC) if z[q, o] in m) for q in range(k)]
        assert check(D, dd, out)
        return dd, out

def my_min(D, A, NC):
    k = 1
    while True:
        if sat_k(D, A, NC, k): return k
        k += 1

def brute(D, A, NC, kmax):
    for k in range(1, kmax+1):
        for tr in itertools.product(range(k), repeat=k*A):
            dd = [list(tr[q*A:(q+1)*A]) for q in range(k)]
            for out in itertools.product(range(NC), repeat=k):
                if check(D, dd, out): return k
    return None

def main(N, seed0):
    bad = 0; stats = {}
    for i in range(N):
        rng = random.Random(seed0 + i)
        inst = gen(rng); n, A, NC, succ, col, init = inst
        D = det(inst)
        if len(D[0]) > 400: continue
        bf = lazymin.BitFilter(n=n, syms=list(range(A)), colours=list(range(NC)), succ=[row[:] for row in succ], col=col[:], init=init)
        m = lazymin.solve(bf=bf, time_limit=120)["min"]
        if m is None: print("skip (lazy unsolved)", seed0+i); continue
        try:
            if m > 1 and sat_k(D, A, NC, m - 1, budget=300000): print("LB REFUTED", seed0+i, m); bad += 1
            if not sat_k(D, A, NC, m, budget=300000): print("UB REFUTED", seed0+i, m); bad += 1
        except TimeoutError:
            print("own SAT budget exceeded", seed0+i, m); continue
        stats[m] = stats.get(m, 0) + 1
        if m <= 2 and A <= 2:
            b = brute(D, A, NC, 3)
            if b != m: print("BRUTE MISMATCH", i, b, m); bad += 1
        for kw in (dict(), dict(det_budget=0), dict(symmetry="bfs"), dict(verifier="antichain", det_budget=0),
                   dict(time_limit=0.02), dict(time_limit=0.2, det_budget=0), dict(cover=False, chromatic=False)):
            bf = lazymin.BitFilter(n=n, syms=list(range(A)), colours=list(range(NC)), succ=[row[:] for row in succ], col=col[:], init=init)
            res = lazymin.solve(bf=bf, **kw)
            lb, ub, W = res["lb"], res["ub"], res["witness"]
            ok = lb <= m and (ub is None or ub >= m)
            if W is not None:
                ok = ok and check(D, W[0], W[1]) and len(W[0]) == ub
            if res["optimal"]: ok = ok and res["min"] == m
            if "time_limit" not in kw: ok = ok and res["optimal"]
            if not ok:
                bad += 1; print("MISMATCH", seed0+i, kw, lb, ub, m, res["optimal"])
        if i % 10 == 9: print("progress", i+1, "bad", bad, sorted(stats.items()), flush=True)
    print("seed0", seed0, "N", N, "bad", bad, "min histogram", sorted(stats.items()))

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
