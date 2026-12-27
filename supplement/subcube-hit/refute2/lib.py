"""Refuter-2 own code: filters, Det(F), Bad-free DFA-SAT minimisation (partial simulators and
complete separating DFAs)."""
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

class Filt:
    def __init__(s, nv, Y, E, col, V0):
        s.nv, s.Y, s.E, s.col, s.V0 = nv, list(Y), E, col, list(V0)   # E[(v,y)] = set
    def step(s, S, y):
        out = set()
        for v in S: out |= s.E.get((v, y), set())
        return frozenset(out)

def det(F):
    c0 = frozenset(F.V0); order = [c0]; idx = {c0: 0}; tr = {}
    i = 0
    while i < len(order):
        C = order[i]
        for y in F.Y:
            D = F.step(C, y)
            if D:
                if D not in idx: idx[D] = len(order); order.append(D)
                tr[(i, y)] = idx[D]
        i += 1
    return order, tr

def cell_label(F, C, mode):
    if mode == 'sso':
        cs = {F.col[v] for v in C}; assert len(cs) == 1, 'not SSO'; return cs.pop()
    # separation: col values 'A','R', other
    a = any(F.col[v] == 'A' for v in C); r = any(F.col[v] == 'R' for v in C)
    assert not (a and r), 'not disjoint'
    return 'A' if a else ('R' if r else None)

def incompat_cells(F, order, tr, mode):
    lab = [cell_label(F, C, mode) for C in order]
    N = len(order)
    def clash(a, b):
        if lab[a] is None or lab[b] is None: return False
        return lab[a] != lab[b]
    bad = set()
    # backward closure on cell pairs
    pairs = [(a, b) for a in range(N) for b in range(N) if clash(a, b)]
    bad = set(pairs); stack = list(pairs)
    pred = {}
    for (a, y), b in tr.items(): pred.setdefault((b, y), []).append(a)
    while stack:
        a, b = stack.pop()
        for y in F.Y:
            for a2 in pred.get((a, y), []):
                for b2 in pred.get((b, y), []):
                    if (a2, b2) not in bad: bad.add((a2, b2)); stack.append((a2, b2))
    return lab, bad

def greedy_clique(N, bad):
    best = []
    for start in range(N):
        cl = [start]
        for v in range(N):
            if v != start and all((v, u) in bad for u in cl): cl.append(v)
        if len(cl) > len(best): best = cl
    return best

def sim_sat(F, k, mode='sso', clique=True):
    """mode 'sso': exists partial DFA with k states output-simulating F (single-output F).
       mode 'sep': exists complete DFA with k states accepting cells with 'A', rejecting 'R'."""
    order, tr = det(F); N = len(order)
    lab, bad = incompat_cells(F, order, tr, mode)
    pool = IDPool(); cl = []
    r = lambda q, c: pool.id(('r', q, c))
    t = lambda q, y, q2: pool.id(('t', q, y, q2))
    labels = sorted({l for l in lab if l is not None}, key=str)
    o = lambda q, l: pool.id(('o', q, l))
    for q in range(k):
        for y in F.Y:
            lits = [t(q, y, q2) for q2 in range(k)]
            cl += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses
        cl += CardEnc.atmost([o(q, l) for l in labels], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    cl.append([r(0, 0)])
    for (c, y), d in tr.items():
        for q in range(k):
            cl.append([-r(q, c)] + [t(q, y, q2) for q2 in range(k)])
            for q2 in range(k): cl.append([-r(q, c), -t(q, y, q2), r(q2, d)])
    for c in range(N):
        if lab[c] is not None:
            for q in range(k): cl.append([-r(q, c), o(q, lab[c])])
    if clique:
        # clique of pairwise-incompatible cells containing the initial cell 0; pin cell C[i] to state i
        best = [0]
        for start in range(N):
            cand = [0] + ([start] if start != 0 and (0, start) in bad else [])
            for v in range(N):
                if v not in cand and all((v, u) in bad for u in cand): cand.append(v)
            if len(cand) > len(best): best = cand
        if len(best) > k: return False
        for i, c in enumerate(best): cl.append([r(i, c)])
    s = Cadical153(bootstrap_with=cl); res = s.solve(); s.delete(); return res

def minimize(F, mode='sso', lo=1, hi=None):
    k = lo
    while not sim_sat(F, k, mode): k += 1
    return k
