import itertools, sys, json
from mymin import minimum, beliefs
def graphs(n, connected=True):
    pairs = list(itertools.combinations(range(n), 2)); perms = list(itertools.permutations(range(n)))
    seen = set()
    for mask in range(1 << len(pairs)):
        E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        if connected:
            adj = {v: set() for v in range(n)}
            for a, b in E: adj[a].add(b); adj[b].add(a)
            st, sn = [0], {0}
            while st:
                x = st.pop()
                for y in adj[x] - sn: sn.add(y); st.append(y)
            if len(sn) < n: continue
        can = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in perms)
        if can in seen: continue
        seen.add(can); yield list(can)
def tri_info(n, E):
    S = set(E) | {(b, a) for a, b in E}
    adj = lambda x, y: (x, y) in S
    tp = [e for e in E if any(adj(w, e[0]) and adj(w, e[1]) for w in range(n))]
    has = any(adj(a,b) and adj(b,c) and adj(a,c) for a,b,c in itertools.combinations(range(n),3))
    return has, len(tp)
def strong_index(n, E):
    E = sorted(set(tuple(sorted(e)) for e in E))
    m = len(E)
    if m == 0: return 0
    S = set(E)
    def conf(e, f):
        if set(e) & set(f): return True
        return any(tuple(sorted((x, y))) in S for x in e for y in f)
    C = [[conf(E[i], E[j]) for j in range(m)] for i in range(m)]
    for k in range(1, m + 1):
        col = [-1] * m
        def bt(i):
            if i == m: return True
            for c in range(k):
                if all(not (C[i][j] and col[j] == c) for j in range(i)):
                    col[i] = c
                    if bt(i + 1): return True
            col[i] = -1
            return False
        if bt(0): return k
if __name__ == "__main__":
    NMAX = int(sys.argv[1]); task = sys.argv[2]
    for n in range(3, NMAX + 1):
        bad = 0; gaps = {}; cnt = 0
        for E in graphs(n):
            cnt += 1
            has, t = tri_info(n, E)
            lo = 1 if n <= 4 else n - 1
            if task == 'U':
                m, reach = minimum(n, E, 'U', lo=lo)
                P = len(E)
                if reach != 1 + P + n: print("REACH MISMATCH", n, E, reach)
                ok = (m == n) if not has else (n + 1 <= m <= n + t + 1)
                gaps.setdefault(has, []).append(m - n)
                if has and m - n > t: print("ABOVE n+t", n, E, m, t)
            else:
                cs = strong_index(n, E); pred = n + 1 + cs
                m, reach = minimum(n, E, 'L', lo=max(1, pred - 1))
                ok = (m == pred)
            if not ok: bad += 1; print("VIOLATION", task, n, E, m)
        print(n, cnt, "bad", bad, {k: (min(v), max(v)) for k, v in gaps.items()}, flush=True)
