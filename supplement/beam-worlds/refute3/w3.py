# Refuter #3: independent rebuild of W(F) (directional / undirected), W_glob, part (b); exact min by SAT.
import random, sys, itertools
from pysat.solvers import Cadical153

def subset(V0, tr, letters, col, allC, absorb=(), cap=60000):
    # tr: dict v -> list of (letter, w). absorb: vertices that loop on all letters with colour allC
    succ = {}
    for v, lst in tr.items():
        for a, w in lst: succ.setdefault((v, a), set()).add(w)
    ab = set(absorb)
    def norm(S):
        return 'TOP' if S & ab else S
    s0 = norm(frozenset(V0)); idx = {s0: 0}; order = [s0]; E = {}
    i = 0
    while i < len(order):
        S = order[i]; i += 1
        for a in letters:
            if S == 'TOP': T = 'TOP'
            else:
                T = set()
                for v in S: T |= succ.get((v, a), set())
                if not T: continue
                T = norm(frozenset(T))
            if T not in idx:
                idx[T] = len(order); order.append(T)
                if len(order) > cap: raise RuntimeError('cap')
            E[(idx[S], a)] = idx[T]
    outs = [set(allC) if S == 'TOP' else set().union(*[col[v] for v in S]) for S in order]
    return len(order), E, outs

def sim_exists(n, E, outs, letters, allC, k):
    s = Cadical153(); cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    x = [[nv() for q in range(k)] for I in range(n)]
    t = {(q, a, p): nv() for q in range(k) for a in letters for p in range(k)}
    C = sorted(allC); c = {(q, cc): nv() for q in range(k) for cc in C}
    s.add_clause([x[0][0]])
    for q in range(k):
        s.add_clause([c[q, cc] for cc in C])
        for c1, c2 in itertools.combinations(C, 2): s.add_clause([-c[q, c1], -c[q, c2]])
        for a in letters:
            for p1, p2 in itertools.combinations(range(k), 2):
                s.add_clause([-t[q, a, p1], -t[q, a, p2]])
    for (I, a), J in E.items():
        for q in range(k):
            s.add_clause([-x[I][q]] + [t[q, a, p] for p in range(k)])
            for p in range(k):
                s.add_clause([-x[I][q], -t[q, a, p], x[J][p]])
    for I in range(n):
        for q in range(k):
            s.add_clause([-x[I][q]] + [c[q, cc] for cc in outs[I] ])
    r = s.solve(); s.delete(); return r

def minsim(n, E, outs, letters, allC, kmax=8):
    for k in range(1, kmax + 1):
        if sim_exists(n, E, outs, letters, allC, k): return k
    return None

def brute_min(n, E, outs, letters, allC, kmax=2):
    # brute force over all DFAs with <=kmax states (complete), independent of SAT encoding
    C = sorted(allC)
    for k in range(1, kmax + 1):
        keys = [(q, a) for q in range(k) for a in letters]
        for tt in itertools.product(range(k), repeat=len(keys)):
            d = dict(zip(keys, tt))
            for cs in itertools.product(C, repeat=k):
                # BFS on pairs
                seen = {(0, 0)}; st = [(0, 0)]; ok = True
                while st:
                    I, q = st.pop()
                    if cs[q] not in outs[I]: ok = False; break
                    for a in letters:
                        if (I, a) in E:
                            pr = (E[I, a], d[q, a])
                            if pr not in seen: seen.add(pr); st.append(pr)
                if ok: return k
    return None

# ---------------- world construction (robot.md Sec 3) -----------------
def build_world(V, iota, Y, edges, col, allC, model='dir', single=False):
    # edges: list of (u,y,v). single vertex start iota.
    m = 2 if model == 'dir' else 4
    rho = {'v': 0, 'h': 1 if m == 2 else 2}
    nE = len(edges)
    # drawing: vertices in order, ports distinct
    order = list(V); xs = {}; pos = 0; tailx = {}; headx = {}
    for v in order:
        for i, e in enumerate(edges):
            if e[0] == v: tailx[i] = pos; pos += 1
            if e[2] == v: headx[i] = pos; pos += 1
        pos += 1
    hs = list(range(1, nE + 1)); random.shuffle(hs); h = {i: hs[i] for i in range(nE)}
    span = {i: (min(tailx[i], headx[i]), max(tailx[i], headx[i])) for i in range(nE)}
    # crossing list per edge in order, with role
    cross = {i: [] for i in range(nE)}  # (key, crossing_id, role)
    X = {}
    for e in range(nE):
        for f in range(nE):
            if e == f: continue
            for port, which in ((tailx[e], 0), (headx[e], 2)):
                lo, hi = span[f]
                if lo < port < hi and h[f] < h[e]:
                    xid = (e, which, f)
                    X[xid] = (e, f)
                    # along e: tail vertical goes up (key by height), head vertical goes down
                    key = (0, h[f]) if which == 0 else (2, -h[f])
                    cross[e].append((key, xid, 'v'))
                    dirn = 1 if headx[f] > tailx[f] else -1
                    cross[f].append(((1, dirn * port), xid, 'h'))
    tau = {}
    Tm = 1
    for e in range(nE):
        cross[e].sort()
        t = 1
        for key, xid, role in cross[e]:
            t += 1
            while t % m != rho[role] % m: t += 1
            tau[e, xid] = t; Tm = max(Tm, t)
    T = Tm + 1
    clock = ['s%d' % i for i in range(m)]
    L = lambda t: clock[t % m]
    Lam = list(Y) + clock
    reg_col = {}
    for v in V: reg_col[('room', v)] = set(col[v])
    beams = []  # (a, lam, b)
    def P(e, t):
        u, y, v = edges[e]
        if t == 0: return ('room', u)
        if t == T + 1: return ('room', v)
        for key, xid, role in cross[e]:
            if tau[e, xid] == t: return ('J', xid)
        return ('p', e, t)
    for e in range(nE):
        for t in range(1, T + 2):
            lab = edges[e][1] if t == 1 else L(t)
            beams.append((P(e, t - 1), lab, P(e, t)))
    for e in range(nE):
        for t in range(1, T + 1):
            reg_col.setdefault(P(e, t), set(allC) if not single else {sorted(allC)[0]})
    copies = sorted(allC) if single else [None]
    absorb = []
    signed = Lam + [a + '~' for a in Lam] if model == 'dir' else Lam
    for cp in copies:
        cset = set(allC) if cp is None else {cp}
        for u in V:
            for y in Y:
                K = ('K', u, y, cp); reg_col[K] = cset; absorb.append(K)
                for t in range(1, T + 1):
                    q = ('q', u, y, t, cp); reg_col[q] = cset
                    prev = ('room', u) if t == 1 else ('q', u, y, t - 1, cp)
                    beams.append((prev, y if t == 1 else L(t), q))
                    for w in signed:
                        if w == L(t + 1): continue
                        if w.endswith('~'): beams.append((K, w[:-1], q))
                        else: beams.append((q, w, K))
                for lam in Lam: beams.append((K, lam, K))
            Ku = ('Ku', u, cp); reg_col[Ku] = cset; absorb.append(Ku)
            for lam in Lam: beams.append((Ku, lam, Ku))
            if model == 'dir':
                for lam in Lam: beams.append((Ku, lam, ('room', u)))
            else:
                for s_ in clock: beams.append((('room', u), s_, Ku))
    tr = {}
    for a, lam, b in beams:
        if model == 'dir':
            tr.setdefault(a, []).append((lam, b)); tr.setdefault(b, []).append((lam + '~', a))
        else:
            tr.setdefault(a, []).append((lam, b)); tr.setdefault(b, []).append((lam, a))
    return dict(regions=reg_col, tr=tr, start=('room', iota), letters=signed, absorb=absorb,
                T=T, ncross=len(X), Lam=Lam)

def glob_world(W, allC):
    # Theorem 3: lobby O, self-loops on Lam, gate beam (O, |-, iota); start = all regions
    reg = dict(W['regions']); reg['O'] = set(allC)
    tr = {k: list(v) for k, v in W['tr'].items()}
    for lam in W['Lam']:
        tr.setdefault('O', []).append((lam, 'O')); tr['O'].append((lam + '~', 'O'))
    tr['O'].append(('G', W['start'])); tr.setdefault(W['start'], []).append(('G~', 'O'))
    return dict(regions=reg, tr=tr, V0=list(reg), letters=W['letters'] + ['G', 'G~'], absorb=W['absorb'])

def rand_filter(nv, Y, ne, C, rng):
    V = list(range(nv)); edges = set()
    while len(edges) < ne:
        edges.add((rng.randrange(nv), rng.choice(Y), rng.randrange(nv)))
    col = {v: set(rng.sample(C, rng.choice([1, 1, 2]))) for v in V}
    return V, sorted(edges), col
