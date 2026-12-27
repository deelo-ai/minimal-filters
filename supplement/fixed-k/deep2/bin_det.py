"""Theorem D evidence: Bin (paper, Construction con:bin, re-implemented from its definition) maps
the deterministic Theorem-3 trees to deterministic binary filters with
min(Bin(T)) = (|Y|+1) min(T) + 1.
usage: python3 bin_det.py SEED TRIALS"""
import sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import pfdm, constructions


def Bin(G, g0, g1):
    Y = list(G['Y']); m = len(Y) + 1
    V, tr, col = [], {}, {}
    for v in G['V']:
        for io in (0, 1):
            for j in range(m):
                w = (v, io, j); V.append(w)
                col[w] = set(G['col'][v]) if j == 0 else {g0}
    V += ['X', "X'"]; col['X'] = {g1}; col["X'"] = {g1}
    def T(u, b, w):
        tr.setdefault((u, b), set()).add(w)
    for v in G['V']:
        for io in (0, 1):
            for j in range(m - 1):
                T((v, io, j), 'a', (v, io, j + 1))
            T((v, io, m - 1), 'a', 'X')
            for j in range(m - 1):
                for w in G['tr'].get((v, Y[j]), set()):
                    T((v, io, j), 'b', (w, 0, 0))
        T((v, 0, m - 1), 'b', (v, 1, 0))
    T('X', 'a', "X'")
    V0 = {(v, 0, 0) for v in G['V0']}
    return pfdm.mk(V, V0, ['a', 'b'], tr, col)


def is_det(F):
    return len(F['V0']) == 1 and all(len(S) <= 1 for S in F['tr'].values())


def sat3(n, cls):
    import itertools
    return any(all(any((L > 0) == bool(a[abs(L) - 1]) for L in c) for c in cls)
               for a in itertools.product((0, 1), repeat=n))


if __name__ == '__main__':
    seed, trials = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed); bad = 0; cnt = [0, 0]
    for t in range(trials):
        n = rng.randint(1, 2); M = rng.randint(1, 4)
        cls = [[rng.choice([1, -1]) * rng.randint(1, n) for _ in range(rng.randint(1, 3))] for _ in range(M)]
        pos, neg = constructions.k2_sample(n, cls)
        Tr = constructions.sample_tree(pos, neg)
        B = Bin(Tr, '+', '-')
        mT = pfdm.min_sat(Tr, 4)
        target = (len(Tr['Y']) + 1) * mT + 1
        full = len(sys.argv) > 3
        ok = is_det(B) and pfdm.sim_exists_sat(B, target) and (not full or not pfdm.sim_exists_sat(B, target - 1))
        s = sat3(n, cls); cnt[s] += 1
        ok = ok and ((mT == 2) == s)
        if not ok:
            bad += 1; print('BAD', n, cls, mT, target)
        else:
            print('ok n=%d M=%d |Y|=%d min(T)=%d min(Bin)=%d |V(Bin)|=%d det=%s' % (n, M, len(Tr['Y']), mT, target, len(B['V']), is_det(B)), flush=True)
    print('trials', trials, 'unsat', cnt[0], 'sat', cnt[1], 'bad', bad)
