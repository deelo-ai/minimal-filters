"""Exact SAT test: does a deterministic filter with <= k states output-simulate F (SSO input)?
Encoding = product test (Q1),(Q2) of Theorem 'product test' (valid for SSO input):
  x[v,q]  : pair (v,q) reachable in F x F'
  d[q,y,q']: transition of F'
  c[q,col]: colour of state q
Optional symmetry breaking: a list of strings `reps` that are known to be pairwise
incompatible; rep i is forced into state i (prefixes get run variables).
"""
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import itertools


def simulate_sat(F, k, reps=None, timeout=None):
    V = sorted(F.col, key=str)
    Y = sorted(F.Y, key=str)
    cols = sorted(set(F.col.values()))
    cnt = [0]

    def new():
        cnt[0] += 1
        return cnt[0]
    x = {(v, q): new() for v in V for q in range(k)}
    d = {(q, y, p): new() for q in range(k) for y in Y for p in range(k)}
    c = {(q, cc): new() for q in range(k) for cc in cols}
    cls = []
    # one colour at most per state (at least one if used: implied by Q2 when needed)
    for q in range(k):
        for a, b in itertools.combinations(cols, 2):
            cls.append([-c[(q, a)], -c[(q, b)]])
        for y in Y:
            for p1, p2 in itertools.combinations(range(k), 2):
                cls.append([-d[(q, y, p1)], -d[(q, y, p2)]])
    for v0 in F.V0:
        cls.append([x[(v0, 0)]])
    succ = {}
    for (v, y), ws in F.tr.items():
        succ.setdefault(v, {})[y] = ws
    for v in V:
        for q in range(k):
            cls.append([-x[(v, q)], c[(q, F.col[v])]])
            for y, ws in succ.get(v, {}).items():
                cls.append([-x[(v, q)]] + [d[(q, y, p)] for p in range(k)])
                for p in range(k):
                    for w in ws:
                        cls.append([-x[(v, q)], -d[(q, y, p)], x[(w, p)]])
    if reps is not None:
        assert len(reps) <= k
        # run variables for prefixes of reps
        prefs = set()
        for s in reps:
            for j in range(len(s) + 1):
                prefs.add(tuple(s[:j]))
        z = {(p, q): new() for p in prefs for q in range(k)}
        cls.append([z[((), 0)]])
        for p in prefs:
            for q1, q2 in itertools.combinations(range(k), 2):
                cls.append([-z[(p, q1)], -z[(p, q2)]])
        for p in prefs:
            if len(p) == 0:
                continue
            par, y = p[:-1], p[-1]
            for q in range(k):
                for q2 in range(k):
                    cls.append([-z[(par, q)], -d[(q, y, q2)], z[(p, q2)]])
                # run must be defined (rep strings are in L(F))
                cls.append([-z[(par, q)]] + [d[(q, y, q2)] for q2 in range(k)])
        for i, s in enumerate(reps):
            cls.append([z[(tuple(s), i)]])
    s = Cadical153(bootstrap_with=cls)
    res = s.solve()
    model = s.get_model() if res else None
    s.delete()
    info = dict(vars=cnt[0], clauses=len(cls))
    if res:
        dd = {}
        for (q, y, p), var in d.items():
            if model[var - 1] > 0:
                dd[(q, y)] = p
        info['delta'] = dd
    return res, info
