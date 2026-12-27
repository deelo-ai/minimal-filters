# Faster search for a gap min_nd < min_d (reading R1) on deterministic filters.
import itertools, random, sys
from collections import deque
from ndgap import rand_filter, consistent

def prep(delta, col):
    n = len(delta); m = len(delta[0])
    cand = [U for U in range(1, 1 << n) if consistent(U, col, n)]
    img = {}
    for U in cand:
        for a in range(m):
            I = 0
            for q in range(n):
                if U >> q & 1 and delta[q][a] is not None: I |= 1 << delta[q][a]
            img[(U, a)] = I
    return n, m, cand, img

def surv(fam, delta, n, m, img):
    k = len(fam)
    tg = [[0]*m for _ in range(k)]
    for i, U in enumerate(fam):
        for a in range(m):
            I = img[(U, a)]
            if I == 0: tg[i][a] = (1 << k) - 1; continue
            t = 0
            for j, W in enumerate(fam):
                if I & ~W == 0: t |= 1 << j
            tg[i][a] = t
    init = 0
    for j, W in enumerate(fam):
        if W & 1: init |= 1 << j
    if not init: return False
    seen = {(0, init)}; dq = [(0, init)]
    while dq:
        q, S = dq.pop()
        for a in range(m):
            t = delta[q][a]
            if t is None: continue
            S2 = 0; i = 0; SS = S
            while SS:
                if SS & 1: S2 |= tg[i][a]
                SS >>= 1; i += 1
            if not S2: return False
            if (t, S2) not in seen: seen.add((t, S2)); dq.append((t, S2))
    return True

def closed_cover_min(delta, n, m, cand, img):
    # min deterministic simulator = min closed consistent family with a member containing q0 (R1)
    for k in range(1, n + 1):
        for fam in itertools.combinations(cand, k):
            if not any(W & 1 for W in fam): continue
            ok = True
            for U in fam:
                for a in range(m):
                    I = img[(U, a)]
                    if I and not any(I & ~W == 0 for W in fam): ok = False; break
                if not ok: break
            if ok: return k
    return n

if __name__ == '__main__':
    seed, n, m, ncol, pdef, reps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(seed); hist = {}; gaps = 0
    for r in range(reps):
        delta, col = rand_filter(n, m, ncol, pdef, rng)
        nn, mm, cand, img = prep(delta, col)
        kd = closed_cover_min(delta, nn, mm, cand, img)
        hist[(nn, kd)] = hist.get((nn, kd), 0) + 1
        k = kd - 1
        if k < 1: continue
        found = None
        for fam in itertools.combinations(cand, k):
            cov = 0
            for U in fam: cov |= U
            if cov != (1 << nn) - 1: continue
            if surv(fam, delta, nn, mm, img): found = fam; break
        if found:
            gaps += 1; print('GAP', delta, col, 'd', kd, 'nd<=', k, found, flush=True)
    print('hist(n,min_d)', sorted(hist.items()), 'gaps', gaps)
