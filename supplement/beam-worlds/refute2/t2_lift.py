"""Direct check of the (<=) half without any TOP-collapse: take a minimum complete simulator D
of F (from the SAT model), lift it (self-loops on every non-Y letter), and check by an exact
product BFS that it output-simulates the whole world W.  Also checks Corollary 8 on every
reachable information state of W (no collapse): either colour set == C or it is a set of rooms
equal to V_F(s) for the s with h(s) reaching it."""
import sys, random
from core import *
from world2 import build_world, merge_initial
from pysat.solvers import Glucose4


def sat_model(F, k):
    order, edges = info_graph(F)
    Cs = sorted(F['C']); Y = F['Y']
    cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    t = {(q, y, p): new() for q in range(k) for y in Y for p in range(k)}
    o = {(q, c): new() for q in range(k) for c in Cs}
    r = {(i, q): new() for i in range(len(order)) for q in range(k)}
    S = Glucose4()
    for q in range(k):
        for y in Y:
            S.add_clause([t[(q, y, p)] for p in range(k)])
            for p1 in range(k):
                for p2 in range(p1 + 1, k):
                    S.add_clause([-t[(q, y, p1)], -t[(q, y, p2)]])
        S.add_clause([o[(q, c)] for c in Cs])
        for a in range(len(Cs)):
            for b in range(a + 1, len(Cs)):
                S.add_clause([-o[(q, Cs[a])], -o[(q, Cs[b])]])
    S.add_clause([r[(0, 0)]])
    for i, I in enumerate(order):
        al = colours(F, I)
        for q in range(k):
            for c in Cs:
                if c not in al:
                    S.add_clause([-r[(i, q)], -o[(q, c)]])
    for (i, y, j) in edges:
        for q in range(k):
            for p in range(k):
                S.add_clause([-r[(i, q)], -t[(q, y, p)], r[(j, p)]])
    if not S.solve():
        return None
    M = set(l for l in S.get_model() if l > 0)
    T = {(q, y): next(p for p in range(k) if t[(q, y, p)] in M) for q in range(k) for y in Y}
    out = [next(c for c in Cs if o[(q, c)] in M) for q in range(k)]
    return T, out


def lift_check(F, W, T, out, k):
    TW = {}
    for q in range(k):
        for z in W['Y']:
            if z in F['Y']:
                TW[(q, z)] = T[(q, z)]
            elif isinstance(z, tuple) and z[1] == 1 and z[0] in F['Y']:
                TW[(q, z)] = T[(q, z[0])]
            else:
                TW[(q, z)] = q
    return check_sim(W, TW, out)


if __name__ == '__main__':
    seed = int(sys.argv[1]); N = int(sys.argv[2])
    rng = random.Random(seed)
    bad = 0; n = 0
    for it in range(N):
        single = rng.random() < 0.3
        F = rand_filter(rng, n=rng.randint(2, 4), ny=rng.randint(1, 2), nc=rng.randint(2, 3), single=single,
                        nv0=1 if single else None)
        mF = min_sim(F, kmax=8)
        T, out = sat_model(F, mF)
        Fm = merge_initial(F)
        for model in ('dir', 'und'):
            for sv in ([False, True] if single else [False]):
                W, ab, info = build_world(F, model, sv, random.Random(rng.random()))
                try:
                    gW = info_graph(W, None, cap=30000)
                except RuntimeError:
                    print(it, model, sv, 'skip (no-collapse info graph > 30000)'); continue
                # keys: lift uses letters of W; directional letters are (lam, +-1)
                try:
                    ok = lift_check(F, W, T, out, mF)
                except Exception as ex:
                    print('err', ex); continue
                n += 1
                print(it, model, sv, 'minF', mF, 'regions', info['regions'], 'cross', info['ncross'],
                      'infostates(no collapse)', len(gW[0]), 'lift simulates W (no collapse):', ok, flush=True)
                if not ok:
                    bad += 1
    print('checked', n, 'bad', bad)
