"""Structural (certificate-shaped) refutation search for a given estimator D, following Theorem V:
survivor i; base graph B = (i-position, D-state); SCC-wise maximal killing by pumped closed walks;
unkillable tokens move by the holonomy group H_beta (computed by generators, closed under composition).
Used only to TEST the theorem against exhaustive product BFS (world.check_sim)."""
import sys
sys.setrecursionlimit(10000)

def base_graph(W, Dt, i_pos, q0):
    delta = W['delta']; L = len(delta)
    start = (i_pos, q0); nodes = [start]; idx = {start: 0}; E = {}
    k = 0
    while k < len(nodes):
        a, q = nodes[k]
        for z in range(L):
            if a in delta[z]:
                b = (delta[z][a], Dt[q][z])
                if b not in idx:
                    idx[b] = len(nodes); nodes.append(b)
                E[(k, z)] = idx[b]
        k += 1
    return nodes, E

def sccs(n, E, L):
    adj = [[] for _ in range(n)]
    for (u, z), v in E.items(): adj[u].append(v)
    index = [None]*n; low = [0]*n; on = [False]*n; st = []; comp = [None]*n; c = [0]; cnt = [0]
    def strong(v):
        index[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); on[v] = True
        for w in adj[v]:
            if index[w] is None:
                strong(w); low[v] = min(low[v], low[w])
            elif on[w]:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            while True:
                w = st.pop(); on[w] = False; comp[w] = c[0]
                if w == v: break
            c[0] += 1
    for v in range(n):
        if index[v] is None: strong(v)
    return comp

def killable(W, E, comp, beta, b, L):
    """exists closed walk at beta (inside SCC) undefined at token position b? BFS in pair graph."""
    delta = W['delta']; C = comp[beta]
    seen = {(beta, b)}; st = [(beta, b)]
    while st:
        u, x = st.pop()
        for z in range(L):
            v = E.get((u, z))
            if v is None or comp[v] != C: continue
            if x not in delta[z]: return True
            y = (v, delta[z][x])
            if y not in seen: seen.add(y); st.append(y)
    return False

def refute(W, Dt, Dout, q0=0):
    delta = W['delta']; L = len(delta); col = W['col']
    V0 = list(W['V0'])
    for ii, xi in enumerate(V0):
        nodes, E = base_graph(W, Dt, xi, q0)
        global _cur_nodes
        _cur_nodes = nodes
        comp = sccs(len(nodes), E, L)
        others0 = tuple(sorted(set(V0) - {xi}))  # positions of other tokens (set semantics)
        memo = set()
        def process(beta, toks):
            key = (beta, toks)
            if key in memo: return False
            memo.add(key)
            # 1. maximal kill
            toks = tuple(sorted(b for b in toks if not killable(W, E, comp, beta, b, L)))
            C = comp[beta]
            # 2. spanning tree paths p_v (beta -> v) inside SCC, as position maps on token points
            members = [v for v in range(len(nodes)) if comp[v] == C]
            par = {beta: None}; order = [beta]; k = 0
            while k < len(order):
                u = order[k]; k += 1
                for z in range(L):
                    v = E.get((u, z))
                    if v is not None and comp[v] == C and v not in par:
                        par[v] = (u, z); order.append(v)
            def path(v):
                w = []
                while par[v] is not None:
                    u, z = par[v]; w.append(z); v = u
                return w[::-1]
            def apply(word, pts):
                out = []
                for x in pts:
                    for z in word:
                        x = delta[z][x]   # must be defined (unkillable)
                    out.append(x)
                return tuple(out)
            # reverse paths q_v (v -> beta)
            parr = {beta: None}; orr = [beta]; k = 0
            radj = {}
            for (u, z), v in E.items():
                if comp[u] == C and comp[v] == C: radj.setdefault(v, []).append((u, z))
            while k < len(orr):
                v = orr[k]; k += 1
                for (u, z) in radj.get(v, []):
                    if u not in parr: parr[u] = (v, z); orr.append(u)
            def qpath(u):
                w = []
                while parr[u] is not None:
                    v, z = parr[u]; w.append(z); u = v
                return w
            # Omega: orbit points of the token tuple; group elements as tuples-of-images on the *tuple*
            # generators: closed walks p_u z q_v for SCC edges, plus p_u q_u
            gens = []
            for u in members:
                for z in range(L):
                    v = E.get((u, z))
                    if v is not None and comp[v] == C:
                        gens.append(path(u) + [z] + qpath(v))
                gens.append(path(u) + qpath(u))
            # orbit of the tuple under the generated monoid (finite group action on tuples)
            orb = {toks}; st = [toks]
            while st:
                t = st.pop()
                for g in gens:
                    t2 = apply(g, t)
                    assert len(t2) == len(t)
                    if t2 not in orb: orb.add(t2); st.append(t2)
            # 3. check every base vertex in SCC with every tuple in orbit * p_v
            for v in members:
                a, q = nodes[v]; pv = path(v)
                for t in orb:
                    tv = apply(pv, t)
                    Cset = set(col[a]).union(*[col[x] for x in tv]) if tv else set(col[a])
                    if Dout[q] not in Cset: return True
                    # 4. exits
                    for z in range(L):
                        w2 = E.get((v, z))
                        if w2 is not None and comp[w2] != C:
                            nt = tuple(sorted(set(delta[z][x] for x in tv if x in delta[z])))
                            if process(w2, nt): return True
            return False
        if process(0, others0): return True
    return False
