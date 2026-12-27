import json, itertools
from lib import *
from pysat.solvers import Cadical153
lines = open('../run_det_1.txt').read().splitlines()
def load(j):
    d = json.loads(j); E = {}
    for k, vs in d['d'].items():
        a, y = k.split(','); E[(int(a), y)] = set(vs)
    return Filt(d['n'], d['Y'], E, d['col'], [0])
def quot_min(F):
    order, tr = det(F); N = len(order); lab = [cell_label(F, C, 'sso') for C in order]
    for k in range(1, N + 1):
        # x[c][q]: cell c -> state q (exactly one); delta consistent; outputs consistent
        x = lambda c, q: c * k + q + 1; base = N * k; cl = []
        for c in range(N):
            cl.append([x(c, q) for q in range(k)])
            for q, q2 in itertools.combinations(range(k), 2): cl.append([-x(c, q), -x(c, q2)])
        cl.append([x(0, 0)])
        for (c, y), d in tr.items():
            for (c2, y2), d2 in tr.items():
                if y == y2 and c < c2:
                    for q in range(k):
                        for p in range(k):
                            if True:
                                cl.append([-x(c, q), -x(c2, q), -x(d, p), x(d2, p)])
        for c, c2 in itertools.combinations(range(N), 2):
            if lab[c] != lab[c2]:
                for q in range(k): cl.append([-x(c, q), -x(c2, q)])
        s = Cadical153(bootstrap_with=cl)
        if s.solve(): return k
for L in lines:
    if not L.startswith('GAP'): continue
    j = L[L.index('{"n"'):]; F = load(j); order, tr = det(F)
    lab, bad = incompat_cells(F, order, tr, 'sso'); N = len(order)
    om = max(len(S) for r in range(1, N + 1) for S in itertools.combinations(range(N), r) if all((a, b) in bad for a, b in itertools.combinations(S, 2)))
    mn = next(k for k in range(1, 20) if sim_sat(F, k, clique=False))
    print(L[:L.index('{"n"')][:60], '| own: cells', N, 'omega', om, 'min', mn, 'quot', quot_min(F))
