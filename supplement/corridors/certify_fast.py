"""Faster chain-orbit certificate: orbit sizes via SCC condensation + bitset reachability."""
import sys
from core import reach, post
from certify import incompatible_pairs, chains_of
sys.setrecursionlimit(100000)

def min_orbit(trans, chs):
    idx = {K: i for i, K in enumerate(chs)}
    L = len(chs[0])
    adj = [[] for _ in chs]
    for i, K in enumerate(chs):
        for t in trans:
            Y = tuple(post(t, S) for S in K)
            if all(Y) and len(set(Y)) == L:
                adj[i].append(idx[Y])
    # Tarjan iterative
    N = len(chs); index = [None]*N; low = [0]*N; onst = [False]*N; st = []; comp = [None]*N; c = 0; cnt = 0
    for s in range(N):
        if index[s] is not None: continue
        work = [(s, 0)]
        while work:
            v, pi = work.pop()
            if pi == 0:
                index[v] = low[v] = cnt; cnt += 1; st.append(v); onst[v] = True
            recurse = False
            for j in range(pi, len(adj[v])):
                w = adj[v][j]
                if index[w] is None:
                    work.append((v, j+1)); work.append((w, 0)); recurse = True; break
                elif onst[w]:
                    low[v] = min(low[v], index[w])
            if recurse: continue
            if low[v] == index[v]:
                while True:
                    w = st.pop(); onst[w] = False; comp[w] = c
                    if w == v: break
                c += 1
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
    # components are numbered in reverse topological order (sinks first)
    members = [0]*c
    for v in range(N): members[comp[v]] |= 1 << v
    R = [0]*c
    cadj = [set() for _ in range(c)]
    for v in range(N):
        for w in adj[v]:
            if comp[w] != comp[v]: cadj[comp[v]].add(comp[w])
    for x in range(c):
        r = members[x]
        for y in cadj[x]: r |= R[y]
        R[x] = r
    return min(bin(R[x]).count('1') for x in range(c))

def certify_fast(trans, init, col, verbose=True):
    states, _ = reach(trans, init)
    inc = incompatible_pairs(trans, col, states)
    for i, S in enumerate(states):
        for T in states[i+1:]:
            if S & T not in (S, T) and (S, T) not in inc and (T, S) not in inc:
                if verbose: print("condition (a) fails")
                return None
    n = len(col); T = None
    for L in range(2, n+1):
        chs = chains_of(states, L)
        if not chs: break
        mo = min_orbit(trans, chs)
        if verbose: print("  L=%d #chains=%d min orbit=%d" % (L, len(chs), mo), flush=True)
        T = mo if T is None else min(T, mo)
    b = len(states) if T is None else min(len(states), T)
    if verbose: print("|Reach|=%d certified min >= %d" % (len(states), b))
    return b

if __name__ == "__main__":
    from family import letters
    n = int(sys.argv[1]); sub = sys.argv[2]; init = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    Lt = letters(n); trans = [Lt[x] for x in sub]
    print("n", n, "letters", sub, "init", bin(init))
    certify_fast(trans, init, [1 << v for v in range(n)])
