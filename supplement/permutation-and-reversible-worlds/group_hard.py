"""Group worlds: (1) k=1 coNP-hardness reduction from 3-SAT (every letter a permutation);
(2) phase padding: min(F x Z_k) = k * min(F).
Usage: python3 group_hard.py cnf SEED N      |   python3 group_hard.py pad SEED N
"""
import sys, random, itertools
from pfdm import sat_min, is_reversible
from group_test import random_world


def cnf_world(nvars, clauses):
    """letters lam_k (flip variable k), mu (flip layer); undirected model (all involutions)."""
    V = []; vid = {}
    def vx(nm):
        vid[nm] = len(V); V.append(nm)
    vx(('T', 0)); vx(('T', 1))
    for j, cl in enumerate(clauses):
        for beta in itertools.product((0, 1), repeat=3):
            for layer in (0, 1):
                vx(('Q', j, beta, layer))
    letters = ['lam%d' % k for k in range(nvars)] + ['mu']
    delta = {z: {} for z in letters}
    for k in range(nvars):
        delta['lam%d' % k][vid[('T', 0)]] = vid[('T', 0)]; delta['lam%d' % k][vid[('T', 1)]] = vid[('T', 1)]
    delta['mu'][vid[('T', 0)]] = vid[('T', 1)]; delta['mu'][vid[('T', 1)]] = vid[('T', 0)]
    col = [None] * len(V)
    col[vid[('T', 0)]] = frozenset([1]); col[vid[('T', 1)]] = frozenset([0])
    for j, cl in enumerate(clauses):
        vars_ = [abs(l) - 1 for l in cl]
        for beta in itertools.product((0, 1), repeat=3):
            for layer in (0, 1):
                u = vid[('Q', j, beta, layer)]
                sat = any((beta[p] == 1) == (cl[p] > 0) for p in range(3))
                col[u] = frozenset([0]) if layer == 1 or not sat else frozenset([1])
                delta['mu'][u] = vid[('Q', j, beta, 1 - layer)]
                for k in range(nvars):
                    if k in vars_:
                        p = vars_.index(k); b2 = list(beta); b2[p] ^= 1
                        delta['lam%d' % k][u] = vid[('Q', j, tuple(b2), layer)]
                    else:
                        delta['lam%d' % k][u] = u
    V0 = [vid[('T', 0)]] + [vid[('Q', j, (0, 0, 0), 0)] for j in range(len(clauses))]
    return V0, delta, letters, col


def satisfiable(nvars, clauses):
    for a in itertools.product((0, 1), repeat=nvars):
        if all(any((a[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in clauses):
            return True
    return False


def pad(n, letters, delta, col, V0, k, mode):
    # vertices (v, j) -> v*k + j
    d2 = {}
    for z in letters:
        d2[z] = {v * k + j: delta[z][v] * k + j for v in delta[z] for j in range(k)}
    if mode == 'dir':
        d2['nu'] = {v * k + j: v * k + (j + 1) % k for v in range(n) for j in range(k)}
        d2['NU'] = {v * k + j: v * k + (j - 1) % k for v in range(n) for j in range(k)}
        l2 = letters + ['nu', 'NU']
    else:
        # undirected: a k-cycle needs two involutions (dihedral); use reflections s0: j->-j, s1: j->1-j
        d2['s0'] = {v * k + j: v * k + (-j) % k for v in range(n) for j in range(k)}
        d2['s1'] = {v * k + j: v * k + (1 - j) % k for v in range(n) for j in range(k)}
        l2 = letters + ['s0', 's1']
    col2 = [frozenset((c, j) for c in col[v]) for v in range(n) for j in range(k)]
    return d2, l2, col2, [v * k for v in V0]


def main():
    what = sys.argv[1]; seed = int(sys.argv[2]); N = int(sys.argv[3])
    rng = random.Random(seed)
    if what == 'cnf':
        bad = 0; ns = 0
        for it in range(N):
            nv = 3; m = rng.randint(6, 14)
            cls = []
            for _ in range(m):
                vs = rng.sample(range(1, nv + 1), 3)
                cls.append([v if rng.random() < 0.5 else -v for v in vs])
            V0, delta, letters, col = cnf_world(nv, cls)
            assert all(len(d) == len(col) for d in delta.values())  # every letter total
            assert is_reversible(delta, {z: z for z in letters})
            k, _, ninfo = sat_min(V0, delta, letters, col, kmax=3)
            s = satisfiable(nv, cls)
            ns += s
            if (k == 1) != (not s):
                bad += 1; print('MISMATCH', cls, k, s)
        print('cnf: checked', N, 'satisfiable', ns, 'mismatches', bad)
    else:
        bad = 0; hist = {}
        for it in range(N):
            mode = rng.choice(['dir', 'und'])
            n, letters, delta, perms, col, V0 = random_world(rng, 4, mode)
            k = rng.randint(2, 3)
            m1, _, _ = sat_min(V0, delta, letters, col, kmax=30)
            d2, l2, col2, V02 = pad(n, letters, delta, col, V0, k, mode)
            m2, _, _ = sat_min(V02, d2, l2, col2, kmax=k * m1 + 2)
            key = (mode, m1, k, m2)
            hist[key] = hist.get(key, 0) + 1
            if m2 != k * m1:   # round 2: counted for BOTH models
                bad += 1; print('PAD MISMATCH', it, m1, k, m2)
        print('pad: checked', N, 'mismatches (dir and und)', bad)
        for key in sorted(hist): print('  (mode,min,k,min_padded)', key, hist[key])


if __name__ == '__main__':
    main()
