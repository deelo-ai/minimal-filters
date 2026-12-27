# Grid filter G_n (deterministic, multi-output-free): nondeterministic simulators with 4n (R1) / 4n+1 (R2)
# vertices; every deterministic simulator needs n^2+2n states (fooling set, both readings).
import sys, itertools
from collections import deque
from ndgap import survives
n = int(sys.argv[1])
# states: 0=q0, cells 1..n^2, leaves1 (i,j), leaves2 (i,j)
cell = lambda i, j: 1 + i * n + j
l1 = lambda i, j: 1 + n * n + i * n + j
l2 = lambda i, j: 1 + 2 * n * n + i * n + j
N = 1 + 3 * n * n
letters = ['t1', 't2'] + [('z', i, j) for i in range(n) for j in range(n)]
L = {x: k for k, x in enumerate(letters)}; m = len(letters)
delta = [[None] * m for _ in range(N)]
for i in range(n):
    for j in range(n):
        delta[0][L[('z', i, j)]] = cell(i, j)
        delta[cell(i, j)][L['t1']] = l1(i, j); delta[cell(i, j)][L['t2']] = l2(i, j)
MU = 1; A = lambda i: 1 << (1 + i); B = lambda j: 1 << (1 + n + j)
col = [0] * N; col[0] = MU
for i in range(n):
    for j in range(n):
        col[cell(i, j)] = MU; col[l1(i, j)] = A(i); col[l2(i, j)] = B(j)
bits = lambda S: sum(1 << x for x in S)
rows = [bits([cell(i, j) for j in range(n)]) for i in range(n)]
cols = [bits([cell(i, j) for i in range(n)]) for j in range(n)]
L1 = [bits([l1(i, j) for j in range(n)]) for i in range(n)]
L2 = [bits([l2(i, j) for i in range(n)]) for j in range(n)]
famR1 = [rows[0] | 1] + rows[1:] + cols + L1 + L2
famR2 = [1] + rows + cols + L1 + L2
print('n', n, '|F| =', N)
print('R1 nondet family size', len(famR1), 'valid:', survives(tuple(famR1), delta, N, m, False))
print('R2 nondet family size', len(famR2), 'valid:', survives(tuple(famR2), delta, N, m, True))
# fooling set for deterministic simulators: strings z_ij, z_ij t1 (one per i), z_ij t2 (one per j)
def run(s):
    q = 0
    for y in s:
        q = delta[q][L[y]]
        if q is None: return None
    return q
def incompatible(q, p):
    seen = {(q, p)}; dq = deque([(q, p)])
    while dq:
        a, b = dq.popleft()
        if col[a] & col[b] == 0: return True
        for y in range(m):
            x, z = delta[a][y], delta[b][y]
            if x is not None and z is not None and (x, z) not in seen: seen.add((x, z)); dq.append((x, z))
    return False
K = [[('z', i, j)] for i in range(n) for j in range(n)] + [[('z', i, 0), 't1'] for i in range(n)] + [[('z', 0, j), 't2'] for j in range(n)]
st = [run(s) for s in K]
ok = all(incompatible(st[a], st[b]) for a in range(len(K)) for b in range(a + 1, len(K)))
print('fooling set size', len(K), '= n^2+2n:', len(K) == n * n + 2 * n, 'pairwise incompatible:', ok)
# matching deterministic simulator (closed cover, R1): {q0 + cell(0,0)}, other singletons, L1_i, L2_j
cover = [1 | (1 << cell(0, 0))] + [1 << cell(i, j) for i in range(n) for j in range(n) if (i, j) != (0, 0)] + L1 + L2
def closed(fam, R2):
    for U in fam:
        for a in range(m):
            img = 0; alld = True
            for q in range(N):
                if U >> q & 1:
                    t = delta[q][a]
                    if t is None: alld = False
                    else: img |= 1 << t
            if img and (R2 and not alld): return False
            if img and not any(img & ~W == 0 for W in fam): return False
    return True
print('deterministic closed cover of size', len(cover), 'valid (R1):', closed(cover, False))
