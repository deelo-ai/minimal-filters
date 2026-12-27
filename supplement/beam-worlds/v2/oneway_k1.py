"""PSPACE-hardness of 'min<=1' for planar one-way worlds without aliasing, unknown dock
(Theorem R(a)).  Complete DFAs A_1..A_m over Y={a,b} -> clocked planar one-way world
+ clock component Z (with sink K) + probe room P.  Claim: min<=1  iff  no s in Y^+ is
accepted by all A_i."""
import random, sys
from collections import deque
from core2 import F2, info_states, k1
from labels import drawing
SINGLE = False
def build(dfas, seed):
    rnd = random.Random(seed)
    clk = ['s0', 's1']; Lc = lambda t: clk[t % 2]; Y = [('y', 'a'), ('y', 'b')]
    E = []; col = {}; V0 = []
    d, c = frozenset('d'), frozenset('c')
    cd = c if SINGLE else frozenset('cd')   # one answer per region if SINGLE
    Tmax = 2; comps = []
    for i, (n, delta, start, acc) in enumerate(dfas):
        V = [(i, 'r', q) for q in range(n)]
        Ed = {((i, 'r', q), Y[x], (i, 'r', delta[q][x])) for q in range(n) for x in (0, 1)}
        edges, along, nc = drawing(V, Ed, rnd)
        times = {}; last = 1
        for k in range(len(edges)):
            t = 1
            for (_, X, role) in along.get(k, []):
                t += 1
                while t % 2 != (0 if role == 'V' else 1): t += 1
                times[(k, t)] = (i, X); last = max(last, t)
        comps.append((i, V, edges, times, acc)); Tmax = max(Tmax, last + 1)
    T = Tmax
    for (i, V, edges, times, acc) in comps:
        for v in V: col[v] = d if v[2] in acc else cd
        V0.append((i, 'r', dfas[i][2]))
        def P(k, t):
            if t == 0: return edges[k][0]
            if t == T + 1: return edges[k][2]
            return times.get((k, t), (i, 'p', k, t))
        for k, (u, y, v) in enumerate(edges):
            for t in range(1, T + 2):
                a, b = P(k, t - 1), P(k, t)
                E.append((a, y if t == 1 else Lc(t), b))
                if b not in col: col[b] = cd
    letters = Y + clk + ['pi']
    Z = [('Z', t) for t in range(T + 1)]; K = ('K',)
    for zz in Z: col[zz] = d
    col[K] = cd; V0.append(Z[0])
    for y in Y: E.append((Z[0], y, Z[1]))
    for t in range(1, T + 1):
        E.append((Z[t], Lc(t + 1), Z[(t + 1) % (T + 1)]))
    for t in range(T + 1):
        fw = Y if t == 0 else [Lc(t + 1)]
        for z in letters:
            if z not in fw and z != 'pi': E.append((Z[t], z, K))
    for z in letters: E.append((K, z, K))
    Pr = ('P',); col[Pr] = c; V0.append(Pr); E.append((Pr, 'pi', Pr))
    succ = {}
    for (a, z, b) in E:
        assert succ.get((a, z), b) == b, 'nondeterministic'; succ[(a, z)] = b
    return F2(V0, set(E), col, letters), T
def common_nonempty(dfas):
    st = tuple(D[2] for D in dfas); seen = {st}; dq = deque([st]); first = True
    frontier = set()
    # BFS over Y^+ : start from successors of the start tuple
    seen = set(); dq = deque()
    for x in (0, 1):
        s = tuple(D[1][q][x] for D, q in zip(dfas, st))
        if s not in seen: seen.add(s); dq.append(s)
    while dq:
        s = dq.popleft()
        if all(q in D[3] for D, q in zip(dfas, s)): return True
        for x in (0, 1):
            s2 = tuple(D[1][q][x] for D, q in zip(dfas, s))
            if s2 not in seen: seen.add(s2); dq.append(s2)
    return False
if __name__ == '__main__':
    s0, N = int(sys.argv[1]), int(sys.argv[2]); SINGLE = len(sys.argv) > 3 and sys.argv[3] == 'single'; bad = 0; cnt = {True: 0, False: 0}; mx = 0
    for i in range(N):
        R = random.Random(s0 * 1000 + i); dfas = []
        for _ in range(R.randint(1, 3)):
            n = R.randint(1, 4)
            delta = [[R.randrange(n), R.randrange(n)] for q in range(n)]
            acc = set(q for q in range(n) if R.random() < 0.4)
            dfas.append((n, delta, R.randrange(n), acc))
        F, T = build(dfas, i)
        try: det = info_states(F, cap=100000, collapse=False)
        except RuntimeError: print('skip', i); continue
        mx = max(mx, len(det[0]))
        ne = common_nonempty(dfas); cnt[ne] += 1
        if k1(F, det) != (not ne): bad += 1; print('MISMATCH', i, ne)
    print('instances', N, 'nonempty/empty', cnt[True], cnt[False], 'mismatches', bad, 'max info states', mx)
