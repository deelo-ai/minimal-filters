"""Refuter-1 independent test of Corollary C2 (k=1, acyclic beam graphs).
World: reversible, built from beams. Each beam = (u,v,label) ; directional model: letter l maps u->v,
letter l' (=l+B) maps v->u. Labels may be reused across beams provided per-region determinism.
Some dock components are trees, others (mode 'mixed') may contain cycles; formula is applied only to
survivors x whose component is a tree, and the colour is declared refuted by formula if found from such x,
or (for cyclic x) by brute force restricted... -> to keep it clean, in 'mixed' mode we only use worlds in
which ALL docks whose component is cyclic are absent, but non-dock components may be cyclic.
Usage: python3 c2test.py SEED N
"""
import sys, random
from collections import deque

def build(rng):
    n = rng.randint(2, 10); B = rng.randint(1, 4)
    # random forest on n vertices plus extra cyclic component vertices
    beams = []
    out = {}  # (v,letter)->w
    def add(u, v, l):
        if (u, l) in out or (v, l + B) in out or u == v: return False
        if any(out.get((w, l)) == v for w in range(n)) or any(out.get((w, l + B)) == u for w in range(n)): return False
        out[(u, l)] = v; out[(v, l + B)] = u; return True
    parent = {}
    order = list(range(n)); rng.shuffle(order)
    treeverts = order[: max(1, n // 2)]
    for i, v in enumerate(treeverts[1:], 1):
        if rng.random() < 0.85:
            for _ in range(10):
                if add(treeverts[rng.randrange(i)], v, rng.randrange(B)): break
    cyc = order[max(1, n // 2):]
    for _ in range(3 * len(cyc)):
        if len(cyc) >= 1:
            a = rng.choice(cyc); b = rng.choice(cyc)
            add(a, b, rng.randrange(B))
    delta = [dict() for _ in range(2 * B)]
    for (v, l), w in out.items(): delta[l][v] = w
    return n, B, delta, treeverts, cyc

def comps_and_tree(n, delta):
    adj = {v: set() for v in range(n)}; edges = 0
    for d in delta:
        for a, b in d.items(): adj[a].add(b)
    seen = {}; res = []
    for s in range(n):
        if s in seen: continue
        C = [s]; seen[s] = len(res); st = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in seen: seen[w] = len(res); C.append(w); st.append(w)
        res.append(C)
    return seen, res

def run(delta, w, v):
    for z in w:
        if v is None: return None
        v = delta[z].get(v)
    return v

def main():
    seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
    checks = mism = 0
    for _ in range(N):
        n, B, delta, tv, cyc = build(rng); L = 2 * B
        cid, comps = comps_and_tree(n, delta)
        # beam count per component -> tree iff beams = |C|-1
        nbeams = [0] * len(comps)
        for l in range(B):
            for a in delta[l]: nbeams[cid[a]] += 1
        istree = [nbeams[i] == len(C) - 1 for i, C in enumerate(comps)]
        docks = [v for v in range(n) if istree[cid[v]] and rng.random() < 0.5] or [tv[0]]
        docks = docks[:5]
        if not istree[cid[docks[0]]]: continue
        ncol = 3
        col = [frozenset(c for c in range(ncol) if rng.random() < 0.5) or frozenset([rng.randrange(ncol)]) for _ in range(n)]
        for c in range(ncol):
            # truth: BFS over alive sets
            s0 = frozenset(docks); seen = {s0}; dq = deque([s0]); truth = False
            while dq:
                A = dq.popleft()
                if c not in frozenset().union(*[col[a] for a in A]): truth = True; break
                for z in range(L):
                    Bset = frozenset(delta[z][a] for a in A if a in delta[z])
                    if Bset and Bset not in seen: seen.add(Bset); dq.append(Bset)
            # formula
            form = False
            for x in docks:
                # paths from x in its component (BFS words)
                p = {x: []}; dq2 = deque([x])
                while dq2:
                    u = dq2.popleft()
                    for z in range(L):
                        w = delta[z].get(u)
                        if w is not None and w not in p: p[w] = p[u] + [z]; dq2.append(w)
                # Sup: docks y != x not killable by closed walks at x: pair-graph search
                def killable(y):
                    seen2 = {(x, y)}; st = [(x, y)]
                    while st:
                        u, q = st.pop()
                        for z in range(L):
                            if u in delta[z]:
                                if q not in delta[z]: return True
                                nx = (delta[z][u], delta[z][q])
                                if nx not in seen2: seen2.add(nx); st.append(nx)
                    return False
                sup = [y for y in docks if y != x and not killable(y)]
                for a, pa in p.items():
                    cs = set(col[a])
                    for y in sup: cs |= col[run(delta, pa, y)]
                    if c not in cs: form = True
            checks += 1
            if form != truth:
                mism += 1
                if mism < 3: print("MISMATCH", delta, docks, col, c, truth, form)
    print(f"seed={seed} checks={checks} mismatches={mism}")

main()
