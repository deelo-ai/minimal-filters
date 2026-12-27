"""Refuter-2 independent core: hitting number h and fractional tau* for subcube pattern families.
Written from scratch (does not import the track's code)."""
import itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType


def contains(p, s):
    return all(c == '*' or c == x for c, x in zip(p, s))


def columns(fam, m, pts=None):
    """distinct maximal pattern-sets of points (dominance reduction); exact for h and tau*."""
    fam = list(fam)
    if pts is None:
        pts = (''.join(t) for t in itertools.product('01', repeat=m))
    sets = {}
    for s in pts:
        S = frozenset(i for i, p in enumerate(fam) if contains(p, s))
        if S and S not in sets:
            sets[S] = s
    keys = list(sets)
    keep = [S for S in keys if not any(S < T for T in keys)]
    return fam, [(S, sets[S]) for S in keep]


def h_of(fam, m, pts=None, ub=None):
    fam, cols = columns(fam, m, pts)
    n = len(cols)
    lo, hi = 1, (ub if ub is not None else n)
    # verify hi feasible, binary search on smallest k with hitting set of size k
    def feas(k):
        cl = [[j + 1 for j, (S, _) in enumerate(cols) if i in S] for i in range(len(fam))]
        enc = CardEnc.atmost(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter)
        with Glucose4(bootstrap_with=cl + enc.clauses) as g:
            if g.solve():
                mdl = set(v for v in g.get_model() if v > 0)
                return [cols[j][1] for j in range(n) if j + 1 in mdl]
            return None
    best = feas(hi)
    assert best is not None
    while lo < hi:
        mid = (lo + hi) // 2
        r = feas(mid)
        if r is not None:
            hi, best = mid, r
        else:
            lo = mid + 1
    # check witness
    assert all(any(contains(p, s) for s in best) for p in fam)
    return lo, best


def tau_of(fam, m, pts=None):
    fam, cols = columns(fam, m, pts)
    A = np.zeros((len(fam), len(cols)))
    for j, (S, _) in enumerate(cols):
        for i in S:
            A[i, j] = 1
    r = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(len(fam)), bounds=(0, None), method='highs')
    assert r.status == 0
    # dual check
    d = linprog(-np.ones(len(fam)), A_ub=A.T, b_ub=np.ones(len(cols)), bounds=(0, None), method='highs')
    assert abs(-d.fun - r.fun) < 1e-7
    return r.fun


def delta(fam, m, pts=None):
    fam, cols = columns(fam, m, pts)
    return max(len(S) for S, _ in cols)


def product(F, G):
    return [p + q for p in F for q in G]
