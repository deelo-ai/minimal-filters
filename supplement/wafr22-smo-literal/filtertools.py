"""Generic tools (from scratch): determinisation, intersection-semantics outputs,
compatibility, fooling-set check, product test, exact minimum by SAT."""
from collections import deque


class Filter:
    def __init__(self, V, V0, Y, delta, colour):
        self.V = V; self.V0 = frozenset(V0); self.Y = list(Y); self.colour = colour
        self.succ = {}
        for (v, y), ts in delta.items():
            self.succ.setdefault(v, {}).setdefault(y, set()).update(ts)

    def step(self, S, y):
        out = set()
        for v in S:
            out |= self.succ.get(v, {}).get(y, set())
        return frozenset(out)

    def Cunion(self, S):
        c = set()
        for v in S:
            c |= self.colour[v]
        return frozenset(c)

    def Ccap(self, S):
        it = iter(S)
        c = set(self.colour[next(it)])
        for v in it:
            c &= self.colour[v]
        return frozenset(c)

    def det(self):
        """reachable info states with a representative string; transitions."""
        start = self.V0
        rep = {start: ()}
        trans = {}
        dq = deque([start])
        while dq:
            S = dq.popleft()
            for y in self.Y:
                T = self.step(S, y)
                if T:
                    trans[(S, y)] = T
                    if T not in rep:
                        rep[T] = rep[S] + (y,)
                        dq.append(T)
        return rep, trans

    def is_sso(self, rep):
        return all(len(self.Cunion(S)) == 1 for S in rep)

    def consistent(self, U, cache=None):
        """intersection semantics: every reachable U.w has non-empty colour intersection"""
        U = frozenset(U)
        seen = {U}
        dq = deque([U])
        while dq:
            W = dq.popleft()
            if not self.Ccap(W):
                return False
            for y in self.Y:
                X = self.step(W, y)
                if X and X not in seen:
                    seen.add(X); dq.append(X)
        return True

    def compatible(self, S, T):
        return self.consistent(S | T)

    def run(self, s):
        S = self.V0
        for y in s:
            S = self.step(S, y)
            if not S:
                return S
        return S


def product_test(F, D):
    """D = (q0, dt dict (q,y)->q, out dict q->colour).  Intersection-semantics
    simulation check (Theorem 'product test'): returns (ok, reason)."""
    q0, dt, out = D
    P = set((v, q0) for v in F.V0)
    dq = deque(P)
    while dq:
        v, q = dq.popleft()
        if out[q] not in F.colour[v]:
            return False, ('Q2', v, q)
        for y, ts in F.succ.get(v, {}).items():
            if (q, y) not in dt:
                return False, ('Q1', v, q, y)
            q2 = dt[(q, y)]
            for t in ts:
                if (t, q2) not in P:
                    P.add((t, q2)); dq.append((t, q2))
    return True, len(P)


def sat_min_leq(F, rep, trans, k, pin=None, timeout=None):
    """Is there a deterministic filter with <= k states that intersection-simulates F?
    Exact encoding: m[S,q] (some string with info state S reaches q), t[q,y,q'],
    o[q,c].  pin: optional dict S -> list of allowed q (must be justified externally)."""
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc, EncType
    Ss = list(rep)
    idx = {S: i for i, S in enumerate(Ss)}
    cols = sorted({c for S in Ss for c in F.Ccap(S)}, key=str)
    cidx = {c: i for i, c in enumerate(cols)}
    Ys = sorted({y for (_, y) in trans}, key=str)
    yidx = {y: i for i, y in enumerate(Ys)}
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    m = {}
    for S in Ss:
        allowed = range(k) if pin is None or S not in pin else pin[S]
        for q in allowed:
            m[(idx[S], q)] = new()
    t = {(q, yi, q2): new() for q in range(k) for yi in range(len(Ys)) for q2 in range(k)}
    o = {(q, ci): new() for q in range(k) for ci in range(len(cols))}
    cl = []
    S0 = F.V0
    if pin is not None and S0 in pin:
        cl.append([m[(idx[S0], q)] for q in pin[S0]])
    else:
        cl.append([m[(idx[S0], 0)]])  # symmetry: initial state is 0
    # deterministic transitions: at most one target
    for q in range(k):
        for yi in range(len(Ys)):
            lits = [t[(q, yi, q2)] for q2 in range(k)]
            enc = CardEnc.atmost(lits, 1, top_id=nv[0], encoding=EncType.seqcounter)
            nv[0] = max(nv[0], enc.nv); cl.extend(enc.clauses)
        lits = [o[(q, ci)] for ci in range(len(cols))]
        cl.append(lits)
    for (S, y), T in trans.items():
        i, j, yi = idx[S], idx[T], yidx[y]
        for q in range(k):
            if (i, q) not in m:
                continue
            # some transition defined
            cl.append([-m[(i, q)]] + [t[(q, yi, q2)] for q2 in range(k)])
            for q2 in range(k):
                if (j, q2) in m:
                    cl.append([-m[(i, q)], -t[(q, yi, q2)], m[(j, q2)]])
                else:
                    cl.append([-m[(i, q)], -t[(q, yi, q2)]])
    for S in Ss:
        i = idx[S]
        okc = F.Ccap(S)
        for q in range(k):
            if (i, q) not in m:
                continue
            for c, ci in cidx.items():
                if c not in okc:
                    cl.append([-m[(i, q)], -o[(q, ci)]])
    s = Cadical153(bootstrap_with=cl)
    r = s.solve()
    model = s.get_model() if r else None
    s.delete()
    return r, (nv[0], len(cl))
