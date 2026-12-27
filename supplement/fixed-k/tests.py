import itertools, random, sys, time
from pfdm import *
from constructions import *


def chi(n, edges):
    for k in range(1, n + 1):
        for c in itertools.product(range(k), repeat=n):
            if all(c[u] != c[w] for u, w in edges):
                return k


def sat3(nv, cls):
    for a in itertools.product((0, 1), repeat=nv):
        if all(any((L > 0 and a[L - 1]) or (L < 0 and not a[-L - 1]) for L in c) for c in cls):
            return True
    return False


def rand_graph(rng, n, p):
    E = [(u, w) for u in range(n) for w in range(u + 1, n) if rng.random() < p]
    if not E:
        E = [(0, 1)]
    E = [(u, w) if rng.random() < .5 else (w, u) for u, w in E]
    return E


def rand_cnf(rng, nv, m):
    cls = []
    for _ in range(m):
        vs = rng.sample(range(1, nv + 1), min(3, nv))
        cls.append(tuple(v if rng.random() < .5 else -v for v in vs))
    return cls


def test_col(trials, seed):
    rng = random.Random(seed)
    ok = 0
    for t in range(trials):
        n = rng.randint(2, 7)
        E = rand_graph(rng, n, rng.choice([.3, .5, .8]))
        c = chi(n, E)
        F = col_filter(n, E)
        Fs = col_filter(n, E, single_output=True)
        m1 = min_sat(F); m2 = min_sat(Fs)
        assert m1 == c, (n, E, c, m1)
        assert m2 == c + 1, (n, E, c, m2)
        ok += 1
    print('colouring filters: %d/%d agree (min=chi, min=chi+1)' % (ok, trials))


def test_col_brute(trials, seed):
    rng = random.Random(seed)
    for t in range(trials):
        n = rng.randint(2, 5)
        E = rand_graph(rng, n, .6)[:5]
        c = chi(n, E)
        F = col_filter(n, E)
        mb = min_backtrack(F, 5)
        ms = min_sat(F)
        assert mb == ms == c, (n, E, c, mb, ms)
    print('colouring filters: backtracking search = SAT = chi: %d ok' % trials)


def test_k1(trials, seed):
    rng = random.Random(seed)
    cnt = [0, 0]
    for t in range(trials):
        nv = rng.randint(1, 5); m = rng.randint(1, 4 * nv + 2)
        cls = rand_cnf(rng, nv, m)
        F = k1_filter(nv, cls)
        s = sat3(nv, cls)
        one = sim_exists_sat(F, 1)
        assert one == (not s), (nv, cls)
        if nv <= 3: assert sim_exists_backtrack(F, 1) == one
        cnt[s] += 1
    print('k=1 filter: %d trials agree (unsat %d, sat %d)' % (trials, cnt[0], cnt[1]))


def test_k2(trials, seed):
    rng = random.Random(seed)
    cnt = [0, 0]
    for t in range(trials):
        nv = rng.randint(1, 5); m = rng.randint(1, 5 * nv)
        cls = rand_cnf(rng, nv, m)
        pos, neg = k2_sample(nv, cls)
        F = sample_tree(pos, neg)
        s = sat3(nv, cls)
        two = sim_exists_sat(F, 2)
        assert two == s, (nv, cls)
        if nv <= 3: assert sim_exists_backtrack(F, 2) == two
        assert not sim_exists_sat(F, 1)
        Fp = pad(F)
        assert sim_exists_sat(Fp, 3) == s and not sim_exists_sat(Fp, 2)
        cnt[s] += 1
    print('k=2 sample trees (+ padding to k=3): %d trials agree (unsat %d, sat %d)' % (trials, cnt[0], cnt[1]))


def max_appear(F):
    """max over letters y and colour-banks of the number of y-transitions leaving that bank"""
    m = 0
    for y in F['Y']:
        cnt = {}
        for (v, yy), S in F['tr'].items():
            if yy == y and S:
                cnt[F['col'][v]] = cnt.get(F['col'][v], 0) + 1
        if cnt:
            m = max(m, max(cnt.values()))
    return m


def rand_det(rng, n, ny, colsets):
    V = list(range(n)); Y = ['y%d' % i for i in range(ny)]
    tr = {}
    for v in V:
        for y in Y:
            if rng.random() < .45:
                tr[(v, y)] = {rng.randrange(n)}
    col = {v: rng.choice(colsets) for v in V}
    return mk(V, {0}, Y, tr, col)


def test_compress(trials, seed):
    rng = random.Random(seed)
    for t in range(trials):
        n = rng.randint(2, 9); ny = rng.randint(1, 4)
        F = rand_det(rng, n, ny, [{'a'}, {'b'}, {'a', 'b'}, {'c'}])
        r = max(1, max_appear(F))
        Ft, code = auto_compress(F, r)
        # structural check: Det(Ft) restricted to non-free states is the reachable part of F
        st, i0, succ, cols = det(Ft)
        free = free_states(Ft, st, succ, cols)
        inv = {frozenset(c): v for v, c in code.items()}
        for i, S in enumerate(st):
            if 'J' not in S:
                assert S in inv, S
                v = inv[S]
                assert cols[i] == F['col'][v]
            else:
                assert i in free
        m1 = min_sat(F); m2 = min_sat(Ft)
        assert m1 == m2, (m1, m2)
        if n <= 5:
            assert min_backtrack(F, 6) == m1
        if n <= 3 and ny <= 2 and len(Ft['V']) <= 12:
            assert min_backtrack(Ft, 4) == m1
    print('compression: %d random deterministic filters, min preserved and Det structure verified' % trials)


def test_compress_k2(trials, seed):
    rng = random.Random(seed)
    cnt = [0, 0]
    for t in range(trials):
        nv = rng.randint(1, 3); m = rng.randint(1, 4 * nv)
        cls = rand_cnf(rng, nv, m)
        pos, neg = k2_sample(nv, cls)
        F = sample_tree(pos, neg)
        r = max_appear(F)
        Ft, code = auto_compress(F, r)
        s = sat3(nv, cls)
        assert sim_exists_sat(Ft, 2) == s
        assert not sim_exists_sat(Ft, 1)
        cnt[s] += 1
        if t == 0:
            print('   example: |V(F)|=%d, r=%d, |V(compressed)|=%d' % (len(F['V']), r, len(Ft['V'])))
    print('compressed k=2 instances: %d agree (unsat %d, sat %d)' % (trials, cnt[0], cnt[1]))


if __name__ == '__main__':
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    if which in ('all', 'col'): test_col(200, seed)
    if which in ('all', 'colb'): test_col_brute(25, seed)
    if which in ('all', 'k1'): test_k1(300, seed)
    if which in ('all', 'k2'): test_k2(300, seed)
    if which in ('all', 'comp'): test_compress(400, seed)
    if which in ('all', 'compk2'): test_compress_k2(40, seed)
    print('time %.1fs' % (time.time() - t0))
