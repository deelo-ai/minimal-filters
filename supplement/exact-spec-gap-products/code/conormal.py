"""chi and chi_f of co-normal (disjunctive) powers of C5 by SAT / LP (independent check of LB)."""
import itertools, sys
from sep import chi_frac, Cadical153
def conormal_power(n, edges, k):
    adj = set()
    for u, v in edges: adj.add((u, v)); adj.add((v, u))
    V = list(itertools.product(range(n), repeat=k))
    idx = {t: i for i, t in enumerate(V)}
    E = [(idx[a], idx[b]) for a in V for b in V if idx[a] < idx[b] and any((a[i], b[i]) in adj for i in range(k))]
    return list(range(len(V))), E
def colourable(V, E, k, fix=None):
    var = lambda v, c: v * k + c + 1
    cls = [[var(v, c) for c in range(k)] for v in V]
    for u, v in E:
        for c in range(k): cls.append([-var(u, c), -var(v, c)])
    if fix:
        for c, v in enumerate(fix): cls.append([var(v, c)])
    S = Cadical153(bootstrap_with=cls); r = S.solve(); S.delete(); return r
if __name__ == '__main__':
    k = int(sys.argv[1])
    V, E = conormal_power(5, [(i, (i + 1) % 5) for i in range(5)], k)
    # clique for symmetry breaking: {(0,0),(0,2),(1,... )} greedy
    adjs = set(E) | {(b, a) for a, b in E}
    cl = []
    for v in V:
        if all((v, c) in adjs for c in cl): cl.append(v)
    print('k', k, '|V|', len(V), 'clique', len(cl))
    for c in range(len(cl), 40):
        r = colourable(V, E, c, fix=cl)
        print(' colours', c, r, flush=True)
        if r: print('chi(C5^{*%d}) =' % k, c); break
    if k <= 2:
        print('chi_f =', chi_frac(V, E))
