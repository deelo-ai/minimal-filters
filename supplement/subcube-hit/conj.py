"""Test natural conjectures on random SSO filters with exact SAT.
usage: python3 conj.py SEED COUNT NMAX"""
import sys, random, json
from core import *

def rand_sso(rng, n, Y, p, ncol):
    delta = {}
    for v in range(n):
        for y in Y:
            T = [w for w in range(n) if rng.random() < p]
            if T: delta[(v, y)] = T
    V0 = [0] if rng.random() < 0.6 else [0, 1]
    F = Filter(n, Y, delta, [0]*n, V0)
    order, tr = cells(F)
    par = list(range(n))
    def f(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for S in order:
        S = list(S)
        for w in S[1:]: par[f(w)] = f(S[0])
    comp = {}
    col = [0]*n
    for v in range(n):
        r = f(v)
        if r not in comp: comp[r] = rng.randrange(ncol)
        col[v] = comp[r]
    F = Filter(n, Y, delta, col, V0)
    return F

def analyse(F):
    order, tr = cells(F)
    assert is_sso(F, order)
    m = len(order)
    inc = cell_incompat(F, order, tr)
    w = clique_number(m, inc)
    chi = minimize(lambda k: chrom_sat(m, inc, k), lo=max(1, w))
    mn = minimize(lambda k: dfa_sat(F, k, order, tr), lo=chi)
    B = bad(F); reach = reachable_vertices(order)
    mc = minimize(lambda k: cover_sat(F, k, B, reach), lo=1)
    mq = minimize(lambda k: quotient_sat(F, k, order, tr, inc), lo=mn)
    mmis = minimize(lambda k: cover_sat(F, k, B, reach, 'mis'), lo=mn)
    return dict(cells=m, omega=w, chi=chi, min=mn, cover=mc, quot=mq, mis=mmis)

if __name__ == '__main__':
    seed, cnt, nmax = map(int, sys.argv[1:4])
    rng = random.Random(seed)
    stats = {}
    done = 0
    while done < cnt:
        n = rng.randint(3, nmax); Y = ['a', 'b', 'c'][:rng.choice([2, 2, 3])]
        F = rand_sso(rng, n, Y, rng.choice([0.15, 0.25, 0.35]), rng.choice([2, 3]))
        order, _ = cells(F)
        if len(order) < 4 or len(order) > 60: continue
        r = analyse(F); done += 1
        assert r['min'] == r['cover'], ('CELL THEOREM FAILS', r)
        for key in ['omega', 'chi', 'quot', 'mis']:
            if r[key] != r['min']:
                stats.setdefault(key, 0); stats[key] += 1
                if stats[key] <= 3:
                    print('GAP', key, r, json.dumps({'n': F.n, 'Y': F.Y, 'd': {f"{k[0]},{k[1]}": sorted(v) for k, v in F.d.items()}, 'col': F.col, 'V0': sorted(F.V0)}), flush=True)
    print('seed', seed, 'instances', done, 'gaps', stats)
