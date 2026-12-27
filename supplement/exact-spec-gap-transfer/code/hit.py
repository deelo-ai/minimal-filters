"""Exact h (min hitting set of subcubes) and tau* (fractional) for small families. From scratch.
Families: lists of strings over {0,1,*}.  Points: strings over {0,1}."""
import itertools, math
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def contains(p, s):
    return all(c == '*' or c == x for c, x in zip(p, s))

def all_points(m):
    return [''.join(t) for t in itertools.product('01', repeat=m)]

def incidence(fam, pts):
    return [[j for j, s in enumerate(pts) if contains(p, s)] for p in fam]

def h_exact(fam, pts=None, hi=None):
    """least k such that k points of pts hit every pattern (SAT + cardinality, increasing k)."""
    if not fam: return 0
    m = len(fam[0])
    pts = pts or all_points(m)
    inc = incidence(fam, pts)
    lo = 1
    k = lo
    while True:
        if sat_atmost(inc, len(pts), k): return k
        k += 1

def sat_atmost(inc, npts, k):
    top = npts
    cnf_cls = [[j + 1 for j in row] for row in inc]
    card = CardEnc.atmost(lits=list(range(1, npts + 1)), bound=k, top_id=top, encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=cnf_cls + card.clauses) as s:
        return s.solve()

def tau_star(fam, pts=None):
    m = len(fam[0])
    pts = pts or all_points(m)
    inc = incidence(fam, pts)
    A = np.zeros((len(fam), len(pts)))
    for i, row in enumerate(inc):
        A[i, row] = 1
    res = linprog(np.ones(len(pts)), A_ub=-A, b_ub=-np.ones(len(fam)), bounds=(0, None), method='highs')
    assert res.status == 0
    return res.fun

def max_degree(fam, pts=None):
    m = len(fam[0]); pts = pts or all_points(m)
    return max(sum(contains(p, s) for p in fam) for s in pts)

def product(F, G):
    return [p + q for p in F for q in G]
