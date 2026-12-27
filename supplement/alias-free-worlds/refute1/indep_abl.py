"""Independent re-implementation (refuter 1) of Theorem V's certificate search vs brute force.
World: n vertices, L letters, each a random partial injection (NOT inverse-closed unless mode=rev).
D: random complete DFA with k states and outputs.  Truth: BFS over (q, alive set).
Usage: python3 indep.py SEED NWORLDS MODE   (MODE in inj, rev, perm, tree)
"""
import sys, random
from collections import deque

def rand_pinj(rng, n, dens):
    dom = [v for v in range(n) if rng.random() < dens]
    img = rng.sample(range(n), len(dom))
    return dict(zip(dom, img))

def gen_world(rng, mode):
    n = rng.randint(2, 8); L = rng.randint(1, 3)
    delta = []
    if mode == 'inj':
        for _ in range(L): delta.append(rand_pinj(rng, n, rng.choice([0.5, 0.8, 1.0])))
    elif mode == 'perm':
        for _ in range(L): delta.append(rand_pinj(rng, n, 1.0))
        if rng.random() < 0.5: delta.append(rand_pinj(rng, n, 0.7))
    elif mode == 'rev':
        for _ in range(L):
            d = rand_pinj(rng, n, rng.choice([0.6, 0.9, 1.0]))
            delta.append(d); delta.append({b: a for a, b in d.items()})
    ncol = rng.randint(2, 3)
    col = []
    for v in range(n):
        s = {c for c in range(ncol) if rng.random() < 0.55}
        if not s: s = {rng.randrange(ncol)}
        col.append(frozenset(s))
    V0 = rng.sample(range(n), rng.randint(1, min(n, 4)))
    return n, delta, col, V0

def gen_D(rng, k, L, ncol):
    t = [[rng.randrange(k) for _ in range(L)] for _ in range(k)]
    out = [rng.randrange(ncol) for _ in range(k)]
    return t, out

def truth(n, delta, col, V0, t, out):
    L = len(delta)
    s0 = (0, frozenset(V0)); seen = {s0}; dq = deque([s0])
    while dq:
        q, A = dq.popleft()
        if A and out[q] not in frozenset().union(*[col[a] for a in A]):
            return False  # refuted
        for z in range(L):
            B = frozenset(delta[z][a] for a in A if a in delta[z])
            if not B: continue
            s = (t[q][z], B)
            if s not in seen: seen.add(s); dq.append(s)
    return True

def run(delta, word, v):
    for z in word:
        if v is None: return None
        v = delta[z].get(v)
    return v

def certificate_search(n, delta, col, V0, t, out):
    """Theorem V: return True iff D is a simulator (no certificate found)."""
    L = len(delta)
    for x in V0:
        # base B_x
        b0 = (x, 0); states = [b0]; idx = {b0: 0}; E = {}
        i = 0
        while i < len(states):
            a, q = states[i]
            for z in range(L):
                if a in delta[z]:
                    s = (delta[z][a], t[q][z])
                    if s not in idx: idx[s] = len(states); states.append(s)
                    E[(idx[(a, q)], z)] = idx[s]
            i += 1
        N = len(states)
        # SCC via reachability (small)
        reach = []
        for s in range(N):
            R = {s}; st = [s]
            while st:
                u = st.pop()
                for z in range(L):
                    w = E.get((u, z))
                    if w is not None and w not in R: R.add(w); st.append(w)
            reach.append(R)
        comp = [frozenset(w for w in reach[s] if s in reach[w]) for s in range(N)]
        def inS(S, u, z):
            w = E.get((u, z)); return w is not None and w in S
        def killable(S, beta, b):
            seen = {(beta, b)}; st = [(beta, b)]
            while st:
                u, p = st.pop()
                for z in range(L):
                    if inS(S, u, z):
                        if p not in delta[z]: return True
                        nx = (E[(u, z)], delta[z][p])
                        if nx not in seen: seen.add(nx); st.append(nx)
            return False
        def bfs_paths(S, src, fwd=True):
            # words from src to every state (fwd) or from every state to src (not fwd), inside S
            paths = {src: []}; dq = deque([src])
            if fwd:
                while dq:
                    u = dq.popleft()
                    for z in range(L):
                        if inS(S, u, z) and E[(u, z)] not in paths:
                            paths[E[(u, z)]] = paths[u] + [z]; dq.append(E[(u, z)])
            else:
                while dq:
                    u = dq.popleft()
                    for v in S:
                        for z in range(L):
                            if E.get((v, z)) == u and v not in paths:
                                paths[v] = [z] + paths[u]; dq.append(v)
            return paths
        memo = set()
        def process(beta, A):
            key = (beta, A)
            if key in memo: return False
            memo.add(key)
            S = comp[beta]
            T = sorted(b for b in A if (NOKILL or not killable(S, beta, b)))
            p = bfs_paths(S, beta, True); qq = bfs_paths(S, beta, False)
            # generators of H acting on T-orbit tuples (act directly on tuples of positions at beta)
            gens = []
            for u in S:
                for z in range(L):
                    if inS(S, u, z):
                        gens.append(p[u] + [z] + qq[E[(u, z)]])
                gens.append(p[u] + qq[u])
            # orbit of tuple T under generated monoid (finite => group)
            start = tuple(T); orb = {start}; st = [start] if not NOHOL else []
            while st:
                tup = st.pop()
                for g in gens:
                    nt = tuple(run(delta, g, y) for y in tup)
                    assert None not in nt, "unkillable token died (Lemma 4(i) violated)"
                    if nt not in orb: orb.add(nt); st.append(nt)
            for alpha in S:
                a, qst = states[alpha]
                for tup in orb:
                    # U = q_alpha^{-1}(tup): find positions at alpha mapping by q_alpha onto tup;
                    # equivalently apply p_alpha after r_alpha^{-1}... we use direct preimage search
                    U = []
                    for y in tup:
                        pre = [v for v in range(n) if run(delta, qq[alpha], v) == y]
                        assert len(pre) == 1 or len(T) == 0
                        U.append(pre[0])
                    cols = set(col[a])
                    for y in U: cols |= col[y]
                    if out[qst] not in cols: return True
                    for z in range(L):
                        w = E.get((alpha, z))
                        if w is not None and w not in S:
                            A2 = frozenset(delta[z][y] for y in U if y in delta[z])
                            if process(w, A2): return True
            return False
        if process(0, frozenset(v for v in V0 if v != x)): return False
    return True

import os
NOKILL=os.environ.get('NOKILL')=='1'
NOHOL=os.environ.get('NOHOL')=='1'
def main():
    seed, nw, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = random.Random(seed)
    tot = mism = sims = 0
    for it in range(nw):
        n, delta, col, V0 = gen_world(rng, mode)
        ncol = 1 + max(max(c) for c in col)
        for _ in range(6):
            k = rng.randint(1, 4)
            t, out = gen_D(rng, k, len(delta), ncol)
            a = truth(n, delta, col, V0, t, out)
            b = certificate_search(n, delta, col, V0, t, out)
            tot += 1; sims += a
            if a != b:
                mism += 1
                if mism <= 3: print("MISMATCH", n, delta, col, V0, t, out, a, b)
    print(f"mode={mode} seed={seed} pairs={tot} simulators={sims} mismatches={mism}")

if __name__ == '__main__':
    main()
