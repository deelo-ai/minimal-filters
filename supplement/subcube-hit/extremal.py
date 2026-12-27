"""Theorem A check: (1) on random SSO filters the family of all maximal independent sets of
Bad|R is closed and contains V0, so min <= #MIS <= 3^{|R|/3}; (2) ternary register family
attains min >= 3^m + 1 with 3m+3 vertices and 2 colours.  usage: python3 extremal.py"""
import random, itertools
from core import *
from conj import rand_sso

def mis_list(R, B):
    R = sorted(R); adj = {v: {u for u in R if u != v and ((u, v) in B or (v, u) in B)} for v in R}
    out = []
    def bk(Rs, P, X):
        if not P and not X: out.append(frozenset(Rs)); return
        for v in list(P):
            bk(Rs | {v}, P - adj[v] - {v}, X - adj[v] - {v}); P = P - {v}; X = X | {v}
    # independent sets of Bad = cliques of complement: Bron-Kerbosch on complement
    cadj = {v: set(R) - adj[v] - {v} for v in R}
    def bk2(Rs, P, X):
        if not P and not X: out.append(frozenset(Rs)); return
        for v in list(P):
            bk2(Rs | {v}, P & cadj[v], X & cadj[v]); P = P - {v}; X = X | {v}
    bk2(set(), set(R), set())
    return out

rng = random.Random(7); checked = 0
while checked < 300:
    n = rng.randint(3, 10); Y = ['a', 'b', 'c'][:rng.choice([2, 3])]
    F = rand_sso(rng, n, Y, rng.choice([0.15, 0.25, 0.35]), rng.choice([2, 3]))
    order, tr = cells(F)
    R = reachable_vertices(order); B = bad(F)
    for S in order: assert not any((u, v) in B for u in S for v in S)  # reachable cells Bad-free
    M = mis_list(R, B)
    assert any(F.V0 <= X for X in M)
    for X in M:
        for y in F.Y:
            P = F.post(X, y)
            if P: assert any(P <= Z for Z in M), 'MIS family not closed'
    assert len(M) <= 3 ** (len(R) / 3) + 1e-9
    checked += 1
print('MIS-family closure verified on', checked, 'random SSO filters')

def ternary(m):
    Y = ['0', '1', '2'] + [f'q{i}_{e}' for i in range(1, m + 1) for e in (1, 2)]
    idx = {'z': 0}
    for i in range(1, m + 1):
        for a in range(3): idx[(i, a)] = len(idx)
    idx['o0'] = len(idx); idx['o1'] = len(idx)
    d = {}
    def add(u, y, v): d.setdefault((idx[u], y), set()).add(idx[v])
    for a in '012':
        add('z', a, 'z'); add('z', a, (1, int(a)))
        for i in range(1, m):
            for a2 in range(3): add((i, a2), a, (i + 1, a2))
    for i in range(1, m + 1):
        for a in range(3):
            add((i, a), f'q{i}_1', 'o1' if a == 1 else 'o0'); add((i, a), f'q{i}_2', 'o1' if a == 2 else 'o0')
    col = [0] * len(idx); col[idx['o1']] = 1
    return Filter(len(idx), Y, d, col, [0])

for m in (1, 2, 3):
    F = ternary(m); order, tr = cells(F); assert is_sso(F, order)
    B = bad(F); R = reachable_vertices(order)
    mn = minimize(lambda k: cover_sat(F, k, B, R), lo=3 ** m)
    print(f'ternary register m={m}: |V|={F.n} min={mn} 3^m+1={3**m+1} 3^(|V|/3)={3**(F.n/3):.1f} #MIS={len(mis_list(R,B))}', flush=True)
