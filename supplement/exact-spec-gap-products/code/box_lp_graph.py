"""Box LP (Theorem X) on NFA presentations of graph samples A_G (with a redundant nondeterministic copy),
compared with chi_f(G) computed directly.  usage: box_lp_graph.py"""
import itertools
import numpy as np
from scipy.optimize import linprog
from sep import chi_frac
from graph_inst import cycle
def box_lp(n, E):
    # N+: states s, p_u (copies c=0,1), acc ; N-: states s', n_u (copies), rej.  letters u (vertex), ('e',j)
    # S+(u) = {p_u^0, p_u^1}, S-(u) = {n_u^0, n_u^1}; S+(root) = {s}, S-(root) = {s'}; full words -> {acc} or {rej}
    R = set()
    for j, (a, b) in enumerate(E):
        for c in (0, 1):
            for c2 in (0, 1):
                R.add((('p', a, c), ('n', b, c2)))   # a z in P, b z in N  for z = e_j
    R.add(('acc', 'rej'))  # suffix epsilon? acc and rej: L(acc)={eps}=L(rej) -> conflict
    R.add(('s', "s'"))     # root vs root: both have nonempty suffix languages that intersect (u e) -- same type anyway
    types = [(frozenset({('p', u, 0), ('p', u, 1)}), frozenset({('n', u, 0), ('n', u, 1)})) for u in range(n)]
    types += [(frozenset({'acc'}), frozenset()), (frozenset(), frozenset({'rej'}))]
    sp = sorted({q for t in types for q in t[0]}, key=str); sn = sorted({q for t in types for q in t[1]}, key=str)
    cols = []
    # maximal boxes suffice; enumerate via types: a box is determined by which types it contains (U = union)
    for mask in range(1, 1 << len(types)):
        T = [types[i] for i in range(len(types)) if mask >> i & 1]
        Up = set().union(*[t[0] for t in T]); Un = set().union(*[t[1] for t in T])
        if any((a, b) in R for a in Up for b in Un): continue
        cols.append((Up, Un))
    A = np.zeros((len(types), len(cols)))
    for j, (Up, Un) in enumerate(cols):
        for i, (tp, tn) in enumerate(types):
            if tp <= Up and tn <= Un: A[i, j] = -1
    r = linprog(np.ones(len(cols)), A_ub=A, b_ub=-np.ones(len(types)), bounds=(0, None), method='highs')
    return r.fun
for name, n, E in [('C5', 5, cycle(5)), ('C7', 7, cycle(7)), ('K4', 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
                   ('Petersen', 10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)])]:
    print(name, 'box LP %.4f' % box_lp(n, E), 'chi_f(G) %.4f' % chi_frac(list(range(n)), E))
