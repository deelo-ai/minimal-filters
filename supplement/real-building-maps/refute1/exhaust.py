"""python3 exhaust.py NMAX : all simple graphs (incl. disconnected) n<=NMAX up to iso;
checks Thm1/1' (U) and Thm2 (L) with own SAT minimiser mysat.py."""
import itertools, sys, json
from multiprocessing import Pool
from mysat import tracker, feasible

def graphs(n):
    pairs = list(itertools.combinations(range(n), 2)); perms = list(itertools.permutations(range(n)))
    seen = set()
    for mask in range(1 << len(pairs)):
        E = tuple(pairs[i] for i in range(len(pairs)) if mask >> i & 1)
        can = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in perms)
        if can in seen: continue
        seen.add(can); yield can

def comps(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    seen = set(); out = []
    for v in range(n):
        if v in seen: continue
        st = [v]; c = {v}; seen.add(v)
        while st:
            x = st.pop()
            for y in adj[x] - seen: seen.add(y); c.add(y); st.append(y)
        out.append(c)
    return out, adj

def strong_index(E, adj):
    E = list(E); m = len(E)
    if m == 0: return 0
    conf = [[False]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1, m):
            a, b = E[i]; c, d = E[j]
            if {a, b} & {c, d} or any(y in adj[x] for x in (a, b) for y in (c, d)):
                conf[i][j] = conf[j][i] = True
    for k in range(1, m+1):
        col = [-1]*m
        def bt(i):
            if i == m: return True
            for cc in range(min(k, max(col[:i], default=-1)+2)):
                if all(not conf[i][j] or col[j] != cc for j in range(i)):
                    col[i] = cc
                    if bt(i+1): return True
            col[i] = -1; return False
        if bt(0): return k

def mini(n, E, task, lo):
    order, delta = tracker(n, list(E))
    k = max(1, lo)
    # verify lo-1 infeasible
    below = feasible(n, list(E), task, k-1, order, delta) if k > 1 else False
    while not feasible(n, list(E), task, k, order, delta): k += 1
    return k, below, len(order)

def job(arg):
    n, E = arg
    cs, adj = comps(n, E)
    N3 = sum(len(c) for c in cs if len(c) >= 3); N2 = sum(1 for c in cs if len(c) == 2)
    S = set(E)
    tri = [t for t in itertools.combinations(range(n), 3) if (t[0],t[1]) in S and (t[0],t[2]) in S and (t[1],t[2]) in S]
    tp = {e for e in E if any(w in adj[e[0]] and w in adj[e[1]] for w in range(n))}
    predU = max(1, N3 + N2) + (1 if tri else 0)
    U, belowU, reach = mini(n, E, 'U', predU)
    G3 = [e for e in E if any(e[0] in c and len(c) >= 3 for c in cs)]
    res = dict(n=n, E=E, N3=N3, N2=N2, tri=len(tri), t=len(tp), U=U, predU=predU, U_below_feasible=belowU, reach=reach)
    if N3 > 0:
        predL = N3 + strong_index(G3, adj) + 1
        L, belowL, _ = mini(n, E, 'L', predL)
        res.update(L=L, predL=predL, L_below_feasible=belowL)
    return res

if __name__ == "__main__":
    NMAX = int(sys.argv[1])
    todo = [(n, E) for n in range(1, NMAX+1) for E in graphs(n)]
    print("# graphs:", len(todo), flush=True)
    bad = 0
    with Pool(8) as P:
        for r in P.imap_unordered(job, todo):
            flag = []
            if r['U_below_feasible']: flag.append('U_LOWER_BOUND_FAIL')
            if r['tri'] == 0 and r['U'] != r['predU']: flag.append('THM1p_FAIL')
            if r['tri'] and r['U'] > max(1, r['N3']+r['N2']) + r['t'] + 1: flag.append('UPPER_nt1_FAIL')
            if 'L' in r and (r['L'] != r['predL'] or r['L_below_feasible']): flag.append('THM2_FAIL')
            r['flags'] = flag
            if flag: bad += 1
            print(json.dumps(r), flush=True)
    print("# flagged:", bad)
