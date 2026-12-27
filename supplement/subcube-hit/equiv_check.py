"""Theorem C check.  (i) SSO (3 colours) -> disjoint separation: min_sep == max(min(F),2) (dual-rail colour gadget).
(ii) disjoint separation -> 2-colour SSO: min(F') == min_sep + [L(A1) nonempty].
min_sep is computed by a DFA-SAT on separation semantics only."""
import random
from core import *
from conj import rand_sso

def sep_sat(n, Y, d, I, F1, F0, k):
    G = Filter(n, Y, d, [0] * n, I)
    order, tr = cells(G); P = Pool(); cl = []
    dv = {(q, y, p): P.new() for q in range(k) for y in Y for p in range(k)}
    acc = {q: P.new() for q in range(k)}
    r = {(q, i): P.new() for q in range(k) for i in range(len(order))}
    for q in range(k):
        for y in Y: exactly_one([dv[q, y, p] for p in range(k)], P, cl)
    cl.append([r[0, 0]])
    for q in range(k):
        for i, S in enumerate(order):
            if S & F1: cl.append([-r[q, i], acc[q]])
            if S & F0: cl.append([-r[q, i], -acc[q]])
            for y in Y:
                if (i, y) in tr:
                    for p in range(k): cl.append([-r[q, i], -dv[q, y, p], r[p, tr[(i, y)]]])
    with Solver(bootstrap_with=cl) as s: return s.solve()

rng = random.Random(3); done = 0
while done < 120:
    n = rng.randint(3, 8); Y = ['a', 'b', 'c'][:rng.choice([2, 3])]
    F = rand_sso(rng, n, Y, rng.choice([0.2, 0.3]), 3)
    order, tr = cells(F)
    if len(order) < 3 or len(order) > 40: continue
    B = bad(F); R = reachable_vertices(order)
    mF = minimize(lambda k: cover_sat(F, k, B, R))
    # (i) colour bits gadget: letters be1, be2 ; acc1 = n, acc0 = n+1
    d = {k2: set(v) for k2, v in F.d.items()}
    for v in range(n):
        for i in (0, 1):
            d[(v, f'be{i}')] = {n if (F.col[v] >> i) & 1 else n + 1}
            d[(v, f'bf{i}')] = {n + 1 if (F.col[v] >> i) & 1 else n}  # dual rail
    Y2 = F.Y + ['be0', 'be1', 'bf0', 'bf1']
    ms = minimize(lambda k: sep_sat(n + 2, Y2, d, F.V0, frozenset([n]), frozenset([n + 1]), k))
    assert ms == max(mF, 2), (ms, mF)
    # (ii) random disjoint separation instance from F: F1 = colour-1 vertices, F0 = colour-2 vertices
    F1 = frozenset(v for v in range(n) if F.col[v] == 1); F0 = frozenset(v for v in range(n) if F.col[v] == 2)
    ms2 = minimize(lambda k: sep_sat(n, F.Y, F.d, F.V0, F1, F0, k))
    d3 = {k2: set(v) for k2, v in F.d.items()}
    for v in F1: d3[(v, '$')] = {n + 1}
    for v in F0: d3.setdefault((v, '$'), set()).add(n)
    col3 = [0] * n + [0, 1]  # o0 = n (colour 0), o1 = n+1 (colour 1)
    F3 = Filter(n + 2, F.Y + ['$'], d3, col3, F.V0)
    o3, t3 = cells(F3); assert is_sso(F3, o3)
    m3 = minimize(lambda k: cover_sat(F3, k, bad(F3), reachable_vertices(o3)))
    L1 = any(S & F1 for S in order)
    assert m3 == ms2 + (1 if L1 else 0), (m3, ms2, L1)
    done += 1
print('Theorem C identities verified on', done, 'random instances')
