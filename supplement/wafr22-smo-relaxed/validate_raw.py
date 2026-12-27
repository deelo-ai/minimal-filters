"""Validate Lemma S + solver against brute force over ALL raw NFA filters F' with <=2 vertices
(arbitrary edges, initial sets, single colours), R1 union semantics, on tiny random filters."""
import random, itertools, sys
from r1core import Filt, min_le
def simulates(F, k, init, E, cv):
    # E[(u,a)] = set of successors; check: all s in L(F): V'(s) nonempty and colours in c(delta(s))
    start = (F.q0, frozenset(init)); seen = {start}; st = [start]
    while st:
        q, S = st.pop()
        if not S: return False
        if any(cv[u] not in F.col[q] for u in S): return False
        for a in F.letters:
            if (q, a) in F.delta:
                S2 = frozenset(v for u in S for v in E[(u, a)])
                t = (F.delta[(q, a)], S2)
                if t not in seen: seen.add(t); st.append(t)
    return True
def raw_le(F, k):
    L = F.letters; C = F.colours
    pairs = [(u, a) for u in range(k) for a in L]
    for init in range(1, 2**k):
        I = [u for u in range(k) if init >> u & 1]
        for cv in itertools.product(C, repeat=k):
            for bits in itertools.product(range(2**k), repeat=len(pairs)):
                E = {pr: [v for v in range(k) if b >> v & 1] for pr, b in zip(pairs, bits)}
                if simulates(F, k, I, E, cv): return True
    return False
seed, reps = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
bad = 0; dist = {}
for r in range(reps):
    n = rng.choice([2, 3, 4]); L = ['a', 'b']
    delta = {(q, a): rng.randrange(n) for q in range(n) for a in L if rng.random() < 0.75}
    col = [frozenset(c for c in range(3) if rng.random() < 0.5) or frozenset([rng.randrange(3)]) for q in range(n)]
    F = Filt(n, 0, delta, col, L)
    for k in (1, 2):
        a1 = raw_le(F, k); a2 = min_le(F, k)[0]
        dist[(k, a1, a2)] = dist.get((k, a1, a2), 0) + 1
        if a1 != a2: bad += 1; print('MISMATCH', delta, col, k, a1, a2)
print('bad', bad, 'dist (k, raw, lemmaS-sat):', dist)
