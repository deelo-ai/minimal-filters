"""Exp-Tiling -> HCT via reflected Gray code; brute-force equivalence check."""
import itertools, random, sys
from sso_red import brute_hct


def gray(i, n):
    g = i ^ (i >> 1)
    return tuple((g >> (n - 1 - p)) & 1 for p in range(n))  # MSB first




def make_A(n):
    # states: (phase, pos, prev_decoded, run, beta_a, zero_a, zero_b) built lazily
    R = []
    idx = {}
    dl = {}
    def sid(s):
        if s not in idx:
            idx[s] = len(R); R.append(s)
        return idx[s]
    start = ('a', 0, 0, 0, None, True)
    sid(start)
    todo = [start]
    def fin_beta(run, n):
        # trailing ones of decoded number = run; flipped bit index from LSB = run
        if run == n:
            return None
        return n - run  # 1-indexed from MSB within the block
    while todo:
        s = todo.pop()
        for b in (0, 1):
            ph = s[0]
            if ph == 'a':
                _, pos, prev, run, _, za = s
                dec = prev ^ b
                run2 = run + 1 if dec == 1 else 0
                za2 = za and b == 0
                if pos + 1 < n:
                    t = ('a', pos + 1, dec, run2, None, za2)
                else:
                    t = ('b', 0, 0, 0, (fin_beta(run2, n), za2), True)
            elif ph == 'b':
                _, pos, prev, run, inf, zb = s
                dec = prev ^ b
                run2 = run + 1 if dec == 1 else 0
                zb2 = zb and b == 0
                if pos + 1 < n:
                    t = ('b', pos + 1, dec, run2, inf, zb2)
                else:
                    t = ('F', inf[0], fin_beta(run2, n), inf[1] and zb2)
            else:
                t = ('dead',)
            if t not in idx:
                sid(t); todo.append(t)
            dl[(idx[s], b)] = idx[t]
    return (list(range(len(R))), 0, dl), R


def tiling_to_hct(n, Th, H, Vr, t0):
    l = 2 * n
    A, Rn = make_A(n)
    Forb, Bad = set(), set()
    fins = [r for r in A[0] if Rn[r][0] == 'F']
    for r in fins:
        _, ba, bb, org = Rn[r]
        if org:
            for t in range(Th):
                if t != t0:
                    Bad.add((t, r))
    for r in fins:
        for r2 in fins:
            _, ba, bb, _ = Rn[r]
            _, ba2, bb2, _ = Rn[r2]
            for k in range(1, l + 1):
                for t in range(Th):
                    for s in range(Th):
                        bad = False
                        # vertical: a-part = row index i, coordinates 1..n
                        if k <= n:
                            if ba == k and (t, s) not in Vr: bad = True   # nb is below me (i+1)
                            if ba2 == k and (s, t) not in Vr: bad = True  # nb is above
                        else:
                            if bb == k - n and (t, s) not in H: bad = True
                            if bb2 == k - n and (s, t) not in H: bad = True
                        if bad:
                            Forb.add((t, r, s, r2, k))
    return l, Th, A, Forb, Bad


def brute_tiling(n, Th, H, Vr, t0):
    N = 2 ** n
    for tl in itertools.product(range(Th), repeat=N * N):
        if tl[0] != t0: continue
        ok = all((tl[i*N+j], tl[i*N+j+1]) in H for i in range(N) for j in range(N-1)) and \
             all((tl[i*N+j], tl[(i+1)*N+j]) in Vr for i in range(N-1) for j in range(N))
        if ok: return True
    return False


if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1]))
    cnt = {}
    for it in range(int(sys.argv[2])):
        n = rnd.choice([1, 1, 2])
        Th = 2 if n == 2 else rnd.choice([2, 3])
        p = rnd.choice([0.4, 0.6, 0.75])
        H = {(a, b) for a in range(Th) for b in range(Th) if rnd.random() < p}
        Vr = {(a, b) for a in range(Th) for b in range(Th) if rnd.random() < p}
        t0 = rnd.randrange(Th)
        e1 = brute_tiling(n, Th, H, Vr, t0)
        inst = tiling_to_hct(n, Th, H, Vr, t0)
        e2, _ = brute_hct(*inst)
        assert e1 == e2, (n, Th, H, Vr, t0, e1, e2)
        cnt[(n, e1)] = cnt.get((n, e1), 0) + 1
    print('all agree', cnt, '|R| for n=2:', len(make_A(2)[0][0]))
