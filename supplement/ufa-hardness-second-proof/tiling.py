"""Prop 3.1 (Exp-Tiling -> HCT) re-implemented from the text: Gray code addresses, decoding DFA, Forb/Bad."""
import itertools, random, sys

def gray(i, n):
    g = i ^ (i >> 1)
    return format(g, '0%db' % n)

def build_A(n):
    """DFA over {0,1} reading a (n bits) then b (n bits). State = (pos, dec, cnt, betaA, zeroA, zeroB)."""
    r0 = (0, 0, 0, None, True, True)
    def step(r, c):
        pos, dec, cnt, bA, zA, zB = r
        c = int(c)
        if pos == n:  # start of b-part: reset decoder
            dec, cnt = 0, 0
        dec = dec ^ c
        cnt = cnt + 1 if dec == 1 else 0
        if pos < n: zA = zA and c == 0
        else: zB = zB and c == 0
        pos += 1
        if pos == n:  # finished a: record beta_a
            bA = None if cnt == n else n - cnt
            # keep dec/cnt (reset at next symbol)
        return (pos, dec, cnt, bA, zA, zB)
    R = [r0]; dA = {}; i = 0
    while i < len(R):
        r = R[i]
        if r[0] < 2*n:
            for c in '01':
                r2 = step(r, c); dA[(r, c)] = r2
                if r2 not in R: R.append(r2)
        else:
            for c in '01': dA[(r, c)] = r  # never used (length exactly 2n)
        i += 1
    def betaA(r): return r[3]
    def betaB(r):
        cnt = r[2]; return None if cnt == n else n - cnt
    def origin(r): return r[4] and r[5]
    return (R, r0, dA), betaA, betaB, origin

def to_hct(T, Rh, Rv, t0, n):
    A, bA, bB, org = build_A(n)
    R = A[0]; fin = [r for r in R if r[0] == 2*n]
    l = 2*n
    Forb = set(); Bad = set()
    for r in fin:
        if org(r):
            for t in range(T):
                if t != t0: Bad.add((t, r))
    for t in range(T):
        for s in range(T):
            for r in fin:
                for r2 in fin:
                    for k in range(1, n+1):
                        if (bA(r) == k and (t, s) not in Rv) or (bA(r2) == k and (s, t) not in Rv):
                            Forb.add((t, r, s, r2, k))
                    for kap in range(1, n+1):
                        if (bB(r) == kap and (t, s) not in Rh) or (bB(r2) == kap and (s, t) not in Rh):
                            Forb.add((t, r, s, r2, n+kap))
    return l, A, Forb, Bad

def tiling_solve(T, Rh, Rv, t0, n):
    N = 2**n; asg = {}
    cells = [(i, j) for i in range(N) for j in range(N)]
    def bt(idx):
        if idx == len(cells): return True
        i, j = cells[idx]
        for t in range(T):
            if (i, j) == (0, 0) and t != t0: continue
            if i > 0 and (asg[(i-1, j)], t) not in Rv: continue
            if j > 0 and (asg[(i, j-1)], t) not in Rh: continue
            asg[(i, j)] = t
            if bt(idx+1): return True
            del asg[(i, j)]
        return False
    return dict(asg) if bt(0) else None

def rand_tiling(T, p, rng):
    Rh = {(a, b) for a in range(T) for b in range(T) if rng.random() < p}
    Rv = {(a, b) for a in range(T) for b in range(T) if rng.random() < p}
    return Rh, Rv, rng.randrange(T)

if __name__ == '__main__':
    from build_F import hct_solve, rtype
    seed, N, n, Tmax = map(int, sys.argv[1:5]); rng = random.Random(seed)
    # Gray facts check
    for nn in range(1, 6):
        A, bA, bB, org = build_A(nn)
        for i in range(2**nn):
            g = gray(i, nn); r = rtype(A, g + '0'*nn)
            if i < 2**nn - 1:
                h = gray(i+1, nn); diff = [p+1 for p in range(nn) if g[p] != h[p]]
                assert diff == [bA(r)], (nn, i, diff, bA(r))
            else: assert bA(r) is None
            r2 = rtype(A, '0'*nn + g)
            if i < 2**nn - 1:
                h = gray(i+1, nn); diff = [p+1 for p in range(nn) if g[p] != h[p]]
                assert diff == [bB(r2)]
            else: assert bB(r2) is None
    print('Gray/decoder checks OK for n=1..5')
    cnt = {}
    for it in range(N):
        T = rng.randint(1, Tmax); p = rng.choice([0.3, 0.5, 0.7, 0.9])
        Rh, Rv, t0 = rand_tiling(T, p, rng)
        til = tiling_solve(T, Rh, Rv, t0, n)
        l, A, Forb, Bad = to_hct(T, Rh, Rv, t0, n)
        h = hct_solve(l, T, A, Forb, Bad)
        ok = bool(til) == bool(h)
        if h:  # check the correspondence t(cell(i,j)) = tile(i,j) yields a tiling
            tt = {(i, j): h[gray(i, n) + gray(j, n)] for i in range(2**n) for j in range(2**n)}
            ok = ok and tt[(0, 0)] == t0 and all((tt[(i, j)], tt[(i+1, j)]) in Rv for i in range(2**n-1) for j in range(2**n)) \
                 and all((tt[(i, j)], tt[(i, j+1)]) in Rh for i in range(2**n) for j in range(2**n-1))
        cnt[(bool(til), ok)] = cnt.get((bool(til), ok), 0) + 1
    print('n=%d results (tiling,ok):' % n, cnt)
