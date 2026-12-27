"""One undirected beam label: polynomial algorithm (Proposition U1) vs exact SAT."""
import random, sys
from core2 import F2, min_sim
def poly_min(n, adj, V0, col):
    # V_j for j = 0..M ; V_{j+2} = V_j for j >= 2n (Lemma U1)
    M = 2 * n + 4
    seq = [frozenset(V0)]
    for j in range(M + 400):   # long enough horizon, beyond the period argument
        seq.append(frozenset(w for v in seq[-1] for w in adj[v]))
    if not seq[1]:
        return 1
    C = lambda S: frozenset().union(*(col[v] for v in S))
    Cs = [C(S) for S in seq]
    H = 2 * n + 2          # min <= H+2 (tail H, cycle 2)
    best = None
    for tot in range(1, H + 3):
        for t in range(0, tot):
            p = tot - t
            ok = True
            # tail states: C_i nonempty always.  cycle states: class n>=t, n = t+j mod p;
            # beyond 2n everything is 2-periodic, so elements up to max(t,2n)+2p suffice
            lim = max(t, 2 * n) + 2 * p + 2
            for j in range(p):
                inter = None
                for m in range(t + j, lim + 1, p):
                    inter = Cs[m] if inter is None else inter & Cs[m]
                if not inter: ok = False; break
            if ok: return tot
    return None
def rnd(seed):
    R = random.Random(seed); n = R.randint(2, 9)
    adj = {v: set() for v in range(n)}
    for u in range(n):
        for v in range(u, n):
            if R.random() < 0.22: adj[u].add(v); adj[v].add(u)
    col = {v: frozenset(R.sample('abcd', 1 if R.random() < 0.8 else 2)) for v in range(n)}
    V0 = R.sample(range(n), R.randint(1, 3) if n > 2 else 1)
    return n, adj, V0, col
if __name__ == '__main__':
    s0, N = int(sys.argv[1]), int(sys.argv[2]); bad = 0; hist = {}
    for i in range(N):
        n, adj, V0, col = rnd(s0 * 100000 + i)
        E = [(u, 'l', v) for u in adj for v in adj[u]]
        F = F2(V0, E, col, ['l'])
        a = min_sim(F, 30); b = poly_min(n, adj, V0, col)
        # closed formula (Proposition U): min = 1 iff V1 empty or C0 & C1 & C2 nonempty, else 2
        S0 = set(V0); S1 = {w for v in S0 for w in adj[v]}; S2 = {w for v in S1 for w in adj[v]}
        Cf = lambda S: set().union(*(col[v] for v in S)) if S else set()
        f = 1 if (not S1 or (Cf(S0) & Cf(S1) & Cf(S2))) else 2
        if f != a: bad += 1; print('FORMULA MISMATCH', i, a, f)
        hist[a] = hist.get(a, 0) + 1
        if a != b: bad += 1; print('MISMATCH', i, a, b)
    print('checked', N, 'mismatches', bad, 'histogram of minima', dict(sorted(hist.items())))
