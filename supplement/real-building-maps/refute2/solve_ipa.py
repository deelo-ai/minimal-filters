import json, sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from mymin import beliefs
def load(m):
    g = json.load(open('ipa_graphs/%s.json' % m))
    ids = {r['id']: i for i, r in enumerate(g['rooms'])}
    return len(ids), [(ids[d['a']], ids[d['b']]) for d in g['doors']]
def info(n, D):
    S = {(a, b) for a, b in D if a != b} | {(b, a) for a, b in D if a != b}
    P = len({frozenset(e) for e in D})
    tp = {frozenset(e) for e in D if any((w, e[0]) in S and (w, e[1]) in S for w in range(n))}
    tris = sum(1 for a, b, c in itertools.combinations(range(n), 3) if (a, b) in S and (b, c) in S and (a, c) in S)
    return P, len(tp), tris
def feasible(n, D, k, task='U', tl=None):
    B0, Bs, post = beliefs(n, D)
    pool = IDPool(); s = Cadical153()
    R = lambda B, q: pool.id(('R', B, q)); T = lambda q, i, p: pool.id(('T', q, i, p))
    outs = list(range(n)) + (['?'] if task == 'L' else [])
    O = lambda q, o: pool.id(('O', q, o))
    def eo(l):
        s.add_clause(l)
        for c in CardEnc.atmost(l, 1, vpool=pool, encoding=EncType.seqcounter).clauses: s.add_clause(c)
    for q in range(k):
        for i in range(len(D)): eo([T(q, i, p) for p in range(k)])
        eo([O(q, o) for o in outs])
    sing = sorted([B for B in Bs if len(B) == 1], key=lambda B: next(iter(B)))
    assert len(sing) <= k
    for j, B in enumerate(sing): s.add_clause([R(B, j)])
    s.add_clause([R(B0, q) for q in range(k)])
    for (B, i), N in post.items():
        for q in range(k):
            for p in range(k): s.add_clause([-R(B, q), -T(q, i, p), R(N, p)])
    for B in Bs:
        al = set(B) if task == 'U' else ({next(iter(B))} if len(B) == 1 else {'?'})
        for q in range(k):
            for o in outs:
                if o not in al: s.add_clause([-R(B, q), -O(q, o)])
    t0 = time.time(); r = s.solve(); dt = time.time() - t0; s.delete()
    return r, len(Bs), dt
if __name__ == '__main__':
    m = sys.argv[1]; n, D = load(m); P, t, tris = info(n, D)
    print(m, 'n', n, 'doors', len(D), 'P', P, 't', t, 'triangles', tris, 'reach pred', 1 + P + n, flush=True)
    for k in map(int, sys.argv[2:]):
        r, reach, dt = feasible(n, D, k)
        print(m, 'k', k, 'SAT' if r else 'UNSAT', 'reach', reach, '%.1fs' % dt, flush=True)
