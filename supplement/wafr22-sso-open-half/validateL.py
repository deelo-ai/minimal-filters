import random, sys, itertools
from collections import deque
from ssosolve import min_le, post
from validate import brute, randF
import validate
def ok_raw(F, G, mode):
    if not G['init']: return False
    start = (F['q0'], frozenset(G['init'])); seen = {start}; dq = deque([start])
    while dq:
        q, S = dq.popleft()
        for u in S:
            if G['col'][u] not in F['col'][q]: return False
        if mode == 'ssoL' and len(set(G['col'][u] for u in S)) > 1: return False
        for a in range(F['L']):
            if (q, a) not in F['d']: continue
            S2 = post(G, S, a)
            if not S2: return False
            key = (F['d'][(q, a)], S2)
            if key not in seen: seen.add(key); dq.append(key)
    return True
validate.ok_raw = ok_raw
seed, reps = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed); bad = 0; dist = {}
for r in range(reps):
    F = randF(rng, rng.choice([3, 4, 5]), 2, rng.choice([2, 3]))
    for k in (1, 2):
        b = brute(F, k, 'ssoL'); s = min_le(F, k, 'ssoL')[0]
        dist[(k, b)] = dist.get((k, b), 0) + 1
        if b != s: bad += 1; print('BAD', F, k, b, s)
print('bad', bad, dist)
