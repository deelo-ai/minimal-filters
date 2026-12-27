"""Exact SSO R1 minimiser (from scratch, track sso-r1).
Filter F: dict with n (states), L (letters), d {(q,a):q'}, col [set of colours], q0, C (num colours).
Question: exists F' (nondeterministic, multi-initial, single colour per vertex WLOG) with k vertices s.t.
  (SSO)  every string in L(F') reaches a monochromatic vertex set
  (R1)   L(F) subset L(F'), and for s in L(F) every u in V'(s) has colour in col[delta(s)].
SAT (CaDiCaL via pysat) for colours/edges/compat/SSO (exact least-fixpoint over-approximations are sound
because all constraints are monotone), CEGAR for inclusion (exact subset BFS)."""
import itertools, sys
from pysat.solvers import Solver
from collections import deque

class Enc:
    def __init__(self, F, k, mode='sso'):
        self.F, self.k = F, k
        self.nv = 0
        self.cl = []
        n, L, C = F['n'], F['L'], F['C']
        V = range(k)
        new = self.new
        self.col = [[new() for y in range(C)] for u in V]
        self.init = [new() for u in V]
        self.E = [[[new() for v in V] for a in range(L)] for u in V]
        # exactly one colour
        for u in V:
            self.cl.append([self.col[u][y] for y in range(C)])
            for y1 in range(C):
                for y2 in range(y1+1, C):
                    self.cl.append([-self.col[u][y1], -self.col[u][y2]])
        # R[q][u]
        self.R = [[new() for u in V] for q in range(n)]
        q0 = F['q0']
        for u in V:
            self.cl.append([-self.init[u], self.R[q0][u]])
        for (q, a), q2 in F['d'].items():
            for u in V:
                for v in V:
                    self.cl.append([-self.R[q][u], -self.E[u][a][v], self.R[q2][v]])
        for q in range(n):
            for u in V:
                self.cl.append([-self.R[q][u]] + [self.col[u][y] for y in F['col'][q]])
        self.cl.append([self.init[u] for u in V])
        if mode == 'sso':
            # reachable and co-reach
            Rch = [new() for u in V]
            CR = {}
            for u in V:
                for v in V:
                    if u < v:
                        CR[(u, v)] = new()
            def cr(u, v):
                return CR[(min(u, v), max(u, v))]
            for u in V:
                self.cl.append([-self.init[u], Rch[u]])
                for a in range(L):
                    for v in V:
                        self.cl.append([-Rch[u], -self.E[u][a][v], Rch[v]])
            for u in V:
                for v in V:
                    if u < v:
                        self.cl.append([-self.init[u], -self.init[v], cr(u, v)])
            for a in range(L):
                for u in V:
                    for u2 in V:
                        for v2 in V:
                            if u2 < v2:
                                self.cl.append([-Rch[u], -self.E[u][a][u2], -self.E[u][a][v2], cr(u2, v2)])
                for (u, v), x in CR.items():
                    for u2 in V:
                        for v2 in V:
                            if u2 != v2:
                                self.cl.append([-x, -self.E[u][a][u2], -self.E[v][a][v2], cr(u2, v2)])
            for (u, v), x in CR.items():
                for y in range(C):
                    self.cl.append([-x, -self.col[u][y], self.col[v][y]])
                    self.cl.append([-x, -self.col[v][y], self.col[u][y]])
        elif mode == 'ssoL':
            pass
        elif mode == 'det':
            for u in V:
                for v in V:
                    if u < v:
                        self.cl.append([-self.init[u], -self.init[v]])
                for a in range(L):
                    for v in V:
                        for w in V:
                            if v < w:
                                self.cl.append([-self.E[u][a][v], -self.E[u][a][w]])
        # mode 'smo' : multi-output allowed? we keep single colour per vertex (vertex-single-output smo)

    def new(self):
        self.nv += 1
        return self.nv

    def survive(self, s):
        k = self.k
        V = range(k)
        P = [[self.new() for u in V] for t in range(len(s)+1)]
        cl = []
        for u in V:
            cl.append([-P[0][u], self.init[u]])
        for t, a in enumerate(s, 1):
            for v in V:
                zs = []
                for u in V:
                    z = self.new()
                    zs.append(z)
                    cl.append([-z, P[t-1][u]])
                    cl.append([-z, self.E[u][a][v]])
                cl.append([-P[t][v]] + zs)
        cl.append([P[len(s)][u] for u in V])
        return cl

def _survive_through(self, x, l, y):
    """clauses: some path of x ends at vertex l, and from l some y-path exists."""
    k = self.k; V = range(k); cl = []
    P = [[self.new() for u in V] for t in range(len(x) + 1)]
    for u in V: cl.append([-P[0][u], self.init[u]])
    for t, a in enumerate(x, 1):
        for v in V:
            zs = []
            for u in V:
                z = self.new(); zs.append(z); cl.append([-z, P[t-1][u]]); cl.append([-z, self.E[u][a][v]])
            cl.append([-P[t][v]] + zs)
    cl.append([P[len(x)][l]])
    Q = [[self.new() for u in V] for t in range(len(y) + 1)]
    cl.append([Q[0][l]])
    for u in V:
        if u != l: cl.append([-Q[0][u]])
    for t, a in enumerate(y, 1):
        for v in V:
            zs = []
            for u in V:
                z = self.new(); zs.append(z); cl.append([-z, Q[t-1][u]]); cl.append([-z, self.E[u][a][v]])
            cl.append([-Q[t][v]] + zs)
    cl.append([Q[len(y)][u] for u in V])
    return cl
Enc.survive_through = _survive_through

def forced_reach_clauses(enc, s, u, v):
    """clauses: if u and v are both in V'(s) then col[u]==col[v] (forward-forced reach vars)."""
    k = enc.k; V = range(k); cl = []
    X = [[enc.new() for w in V] for t in range(len(s)+1)]
    for w in V:
        cl.append([-enc.init[w], X[0][w]])
    for t, a in enumerate(s, 1):
        for w in V:
            for w2 in V:
                cl.append([-X[t-1][w], -enc.E[w][a][w2], X[t][w2]])
    for y in range(enc.F['C']):
        cl.append([-X[len(s)][u], -X[len(s)][v], -enc.col[u][y], enc.col[v][y]])
        cl.append([-X[len(s)][u], -X[len(s)][v], -enc.col[v][y], enc.col[u][y]])
    return cl

def decode(enc, model):
    ms = set(x for x in model if x > 0)
    k, F = enc.k, enc.F
    col = [next(y for y in range(F['C']) if enc.col[u][y] in ms) for u in range(k)]
    init = [u for u in range(k) if enc.init[u] in ms]
    E = {}
    for u in range(k):
        for a in range(F['L']):
            for v in range(k):
                if enc.E[u][a][v] in ms:
                    E.setdefault((u, a), set()).add(v)
    return dict(k=k, col=col, init=init, E=E)

def post(G, S, a):
    out = set()
    for u in S:
        out |= G['E'].get((u, a), set())
    return frozenset(out)

def checkL(F, G, maxcex=10):
    start = (F['q0'], frozenset(G['init']))
    seen = {start: ()}; dq = deque([start]); bad = []
    while dq:
        q, S = dq.popleft(); s = seen[(q, S)]
        cs = {}
        for u in S: cs.setdefault(G['col'][u], u)
        if len(cs) > 1:
            us = list(cs.values()); bad.append((s, us[0], us[1]))
            if len(bad) >= maxcex: return bad
        for a in range(F['L']):
            if (q, a) not in F['d']: continue
            S2 = post(G, S, a)
            if not S2: continue
            key = (F['d'][(q, a)], S2)
            if key not in seen: seen[key] = s + (a,); dq.append(key)
    return bad

def check(F, G, sso=True, maxcex=20):
    """exact check; returns (ok, list of dead strings) ; also verifies compat & sso (raises if violated)."""
    start = (F['q0'], frozenset(G['init']))
    seen = {start: ()}
    dq = deque([start])
    dead = []
    while dq:
        q, S = dq.popleft()
        s = seen[(q, S)]
        for u in S:
            assert G['col'][u] in F['col'][q], ('compat', s, q, u)
        for a in range(F['L']):
            if (q, a) not in F['d']:
                continue
            S2 = post(G, S, a)
            if not S2:
                dead.append(s + (a,))
                if len(dead) >= maxcex:
                    return False, dead
                continue
            key = (F['d'][(q, a)], S2)
            if key not in seen:
                seen[key] = s + (a,)
                dq.append(key)
    if sso:
        # SSO over all of L(F'): BFS over reached sets
        st = frozenset(G['init'])
        seen2 = {st}
        dq = deque([st])
        while dq:
            S = dq.popleft()
            assert len(set(G['col'][u] for u in S)) <= 1, ('sso', S)
            for a in range(F['L']):
                S2 = post(G, S, a)
                if S2 and S2 not in seen2:
                    seen2.add(S2)
                    dq.append(S2)
    return (not dead), dead

def min_le(F, k, mode='sso', seeds=(), verbose=False, maxit=100000, assumptions_fn=None, extra=None):
    enc = Enc(F, k, mode)
    sol = Solver(name='cadical153', bootstrap_with=enc.cl)
    for s in seeds:
        for c in enc.survive(s):
            sol.add_clause(c)
    if extra:
        for c in extra(enc):
            sol.add_clause(c)
    it = 0
    while True:
        it += 1
        if not sol.solve():
            sol.delete()
            return False, None, it
        G = decode(enc, sol.get_model())
        ok, dead = check(F, G, sso=(mode == 'sso'))
        if ok and mode == 'ssoL':
            bad = checkL(F, G)
            if bad:
                for (s, u, v) in bad:
                    for c in forced_reach_clauses(enc, s, u, v):
                        sol.add_clause(c)
                continue
        if ok:
            sol.delete()
            return True, G, it
        if verbose:
            print('cex', dead[:3], file=sys.stderr)
        for s in dead:
            for c in enc.survive(s):
                sol.add_clause(c)
        if it > maxit:
            raise RuntimeError('maxit')

def minimum(F, mode='sso', lo=1, hi=None):
    if hi is None:
        hi = F['n']
    best = None
    for k in range(lo, hi+1):
        r, G, _ = min_le(F, k, mode)
        if r:
            return k, G
    return None, None
