import random, sys, itertools
from collections import deque
from ssosolve import min_le, post

def ok_raw(F, G, mode):
    start = (F['q0'], frozenset(G['init']))
    if not G['init']: return False
    seen = {start}; dq = deque([start])
    while dq:
        q, S = dq.popleft()
        for u in S:
            if G['col'][u] not in F['col'][q]: return False
        for a in range(F['L']):
            if (q, a) not in F['d']: continue
            S2 = post(G, S, a)
            if not S2: return False
            key = (F['d'][(q, a)], S2)
            if key not in seen: seen.add(key); dq.append(key)
    if mode == 'sso':
        st = frozenset(G['init']); seen2 = {st}; dq = deque([st])
        while dq:
            S = dq.popleft()
            if len(set(G['col'][u] for u in S)) > 1: return False
            for a in range(F['L']):
                S2 = post(G, S, a)
                if S2 and S2 not in seen2: seen2.add(S2); dq.append(S2)
    return True

def brute(F, k, mode):
    V = range(k); L = F['L']
    pairs = [(u, a, v) for u in V for a in range(L) for v in V]
    for cols in itertools.product(range(F['C']), repeat=k):
        for initm in range(1, 2**k):
            init = [u for u in V if initm >> u & 1]
            for em in range(2**len(pairs)):
                E = {}
                for i, (u, a, v) in enumerate(pairs):
                    if em >> i & 1: E.setdefault((u, a), set()).add(v)
                if ok_raw(F, dict(k=k, col=list(cols), init=init, E=E), mode): return True
    return False

def randF(rng, n, L, C):
    d = {}
    for q in range(n):
        for a in range(L):
            if rng.random() < 0.7: d[(q, a)] = rng.randrange(n)
    col = [set(y for y in range(C) if rng.random() < 0.5) or {rng.randrange(C)} for q in range(n)]
    return dict(n=n, L=L, C=C, d=d, col=col, q0=0)

if __name__ == "__main__":
    seed, reps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed); bad = 0; dist = {}
    for r in range(reps):
        F = randF(rng, rng.choice([3, 4, 5]), 2, rng.choice([2, 3]))
        for k in (1, 2):
            b = brute(F, k, 'sso'); s = min_le(F, k, 'sso')[0]
            dist[(k, b)] = dist.get((k, b), 0) + 1
            if b != s: bad += 1; print('BAD', F, k, b, s)
    print('bad', bad, dist)
