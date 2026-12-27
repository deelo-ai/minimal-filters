"""Ablation: Claim A (=> holds always) fails in the <= direction without reversibility."""
import random, sys
from core2 import F2, info_states
from rev_k1 import claimA
s0, N = int(sys.argv[1]), int(sys.argv[2]); sub = strict = 0
for i in range(N):
    R = random.Random(s0 * 100000 + i)
    letters = ['x', 'y']; delta = {}; V = []; V0 = []; col = {}
    for c in range(R.randint(2, 4)):
        vs = [(c, j) for j in range(R.randint(1, 4))]; V += vs
        for v in vs:
            for z in letters:
                if R.random() < 0.7: delta[(v, z)] = R.choice(vs)
            col[v] = frozenset(R.sample('PQR', 1))
        V0.append(vs[0])
    F = F2(V0, [(a, z, b) for (a, z), b in delta.items()], col, letters)
    order, tr, S0 = info_states(F, collapse=False)
    truth = {c for c in F.C if any(c not in F.out(S) for S in order)}
    A = claimA(V0, letters, delta, col, F.C)
    sub += truth <= A; strict += truth < A
print('worlds', N, 'truth subset of claimA:', sub, ' claimA strictly larger (characterisation fails):', strict)
