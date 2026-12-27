# Compare minimal deterministic vs nondeterministic output simulators of a
# DETERMINISTIC (multi-output) filter F, via the family-of-subsets characterization.
# Reading R1: compatibility only for s in L(F) (extra language allowed).
# Reading R2: literal ZS22b Def.3 (C(F',s) subset C(F,s) for all s) => L(F') = L(F).
import itertools, random, sys
from collections import deque

def rand_filter(n, m, ncol, pdef, rng):
    delta = [[(rng.randrange(n) if rng.random() < pdef else None) for a in range(m)] for q in range(n)]
    col = [rng.randrange(1, 1 << ncol) for q in range(n)]
    # keep reachable part
    seen = {0}; dq = deque([0])
    while dq:
        q = dq.popleft()
        for a in range(m):
            t = delta[q][a]
            if t is not None and t not in seen:
                seen.add(t); dq.append(t)
    order = sorted(seen); idx = {q: i for i, q in enumerate(order)}
    d2 = [[(idx[delta[q][a]] if delta[q][a] is not None else None) for a in range(m)] for q in order]
    c2 = [col[q] for q in order]
    return d2, c2

def image(U, a, delta, n):
    img = 0; alldef = True; any_ = False
    for q in range(n):
        if U >> q & 1:
            t = delta[q][a]
            if t is None: alldef = False
            else: img |= 1 << t; any_ = True
    return img, alldef

def consistent(U, col, n):
    c = -1
    for q in range(n):
        if U >> q & 1: c &= col[q]
    return c != 0

def edges(fam, delta, n, m, R2):
    E = {}
    for i, U in enumerate(fam):
        for a in range(m):
            img, alldef = image(U, a, delta, n)
            tg = 0
            if img and (alldef or not R2):
                for j, W in enumerate(fam):
                    if img & ~W == 0: tg |= 1 << j
            E[(i, a)] = (img, tg)
    return E

def survives(fam, delta, n, m, R2):
    E = edges(fam, delta, n, m, R2)
    init = 0
    for j, W in enumerate(fam):
        if W & 1: init |= 1 << j
    if not init: return False
    start = (0, init); seen = {start}; dq = deque([start])
    while dq:
        q, S = dq.popleft()
        for a in range(m):
            t = delta[q][a]
            if t is None: continue
            S2 = 0
            for i in range(len(fam)):
                if S >> i & 1: S2 |= E[(i, a)][1]
            if not S2: return False
            st = (t, S2)
            if st not in seen: seen.add(st); dq.append(st)
    return True

def det_ok(fam, delta, n, m, R2):
    E = edges(fam, delta, n, m, R2)
    G = (1 << len(fam)) - 1
    changed = True
    while changed:
        changed = False
        for i in range(len(fam)):
            if not G >> i & 1: continue
            for a in range(m):
                img, tg = E[(i, a)]
                anydef = any(fam[i] >> q & 1 and delta[q][a] is not None for q in range(n))
                if anydef and not (tg & G):
                    G &= ~(1 << i); changed = True; break
    return any(G >> j & 1 and fam[j] & 1 for j in range(len(fam)))

def minimize(delta, col, R2, kmax):
    n = len(delta); m = len(delta[0])
    cand = [U for U in range(1, 1 << n) if consistent(U, col, n)]
    res = {}
    for k in range(1, kmax + 1):
        for fam in itertools.combinations(cand, k):
            # every state must be covered (reachable states need a member)
            cov = 0
            for U in fam: cov |= U
            if cov != (1 << n) - 1: continue
            if 'nd' not in res and survives(fam, delta, n, m, R2): res['nd'] = (k, fam)
            if 'd' not in res and det_ok(fam, delta, n, m, R2): res['d'] = (k, fam)
            if 'd' in res and 'nd' in res: return res
        if 'nd' in res and 'd' in res: return res
    return res

if __name__ == '__main__':
    seed, n, m, ncol, pdef, reps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(seed)
    gaps = {False: 0, True: 0}; tot = 0
    for r in range(reps):
        delta, col = rand_filter(n, m, ncol, pdef, rng)
        nn = len(delta)
        for R2 in (False, True):
            res = minimize(delta, col, R2, nn)
            kd, knd = res['d'][0], res['nd'][0]
            assert knd <= kd
            if knd < kd:
                gaps[R2] += 1
                print('GAP', 'R2' if R2 else 'R1', 'n', nn, 'delta', delta, 'col', col, 'd', kd, 'nd', knd, 'famnd', res['nd'][1], flush=True)
        tot += 1
    print('instances', tot, 'gapsR1', gaps[False], 'gapsR2', gaps[True])
