"""Raw R1 minimiser with class restriction: 'smo' (any), 'sso' (string single-output on all of L(F')),
'det' (one initial vertex, <=1 successor per (u,a)).  Independent code (refuter #2)."""
from pysat.solvers import Cadical153
from rawsolve import check

def sso_violation(k, I, E, cv, L):
    """BFS on subsets of F'; return a string s in L(F') with |C(F',s)|>1, else None."""
    start = frozenset(I); par = {start: None}; fr = [start]
    while fr:
        nx = []
        for S in fr:
            if len(set().union(*[cv[u] for u in S])) > 1:
                w = []; cur = S
                while par[cur] is not None: cur, a = par[cur]; w.append(a)
                return w[::-1]
            for a in L:
                S2 = frozenset(v for u in S for v in E.get((u, a), ()))
                if S2 and S2 not in par: par[S2] = (S, a); nx.append(S2)
        fr = nx
    return None

def min_le(F, k, cls='smo', maxit=50000):
    n, q0, d, col, L = F
    colours = sorted(set().union(*col), key=str)
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    Iv = [nv() for u in range(k)]
    Ev = {(u, a, v): nv() for u in range(k) for a in L for v in range(k)}
    Xv = [{c: nv() for c in colours} for u in range(k)]
    s = Cadical153()
    for u in range(k):
        s.add_clause([Xv[u][c] for c in colours])
        for i1 in range(len(colours)):
            for i2 in range(i1 + 1, len(colours)): s.add_clause([-Xv[u][colours[i1]], -Xv[u][colours[i2]]])
    for u in range(k - 1):
        for i1 in range(len(colours)):
            for i2 in range(i1): s.add_clause([-Xv[u][colours[i1]], -Xv[u + 1][colours[i2]]])
    if cls == 'det':
        for u in range(k):
            for v in range(u + 1, k): s.add_clause([-Iv[u], -Iv[v]])
            for a in L:
                for v in range(k):
                    for v2 in range(v + 1, k): s.add_clause([-Ev[(u, a, v)], -Ev[(u, a, v2)]])
    def reach_vars(w):
        R = list(Iv); Rs = [R]
        for a in w:
            R2 = []
            for v in range(k):
                r = nv(); terms = []
                for u in range(k):
                    y = nv(); terms.append(y)
                    s.add_clause([-y, R[u]]); s.add_clause([-y, Ev[(u, a, v)]]); s.add_clause([y, -R[u], -Ev[(u, a, v)]])
                s.add_clause([-r] + terms)
                for y in terms: s.add_clause([r, -y])
                R2.append(r)
            R = R2; Rs.append(R)
        return Rs
    it = 0
    while True:
        if not s.solve(): return False, None, it
        m = set(l for l in s.get_model() if l > 0)
        I = [u for u in range(k) if Iv[u] in m]
        E = {}
        for (u, a, v), x in Ev.items():
            if x in m: E.setdefault((u, a), []).append(v)
        cv = [frozenset(c for c in colours if Xv[u][c] in m) for u in range(k)]
        w = check(F, k, I, E, cv)
        it += 1
        if it > maxit: raise RuntimeError('maxit')
        if w is not None:
            Rs = reach_vars(w)
            q = q0; qs = [q]
            for a in w: q = d[(q, a)]; qs.append(q)
            for R, q in zip(Rs, qs):
                for u in range(k):
                    for c in colours:
                        if c not in col[q]: s.add_clause([-R[u], -Xv[u][c]])
            s.add_clause(Rs[-1]); continue
        if cls == 'sso':
            w = sso_violation(k, I, E, cv, L)
            if w is not None:
                R = reach_vars(w)[-1]
                for u in range(k):
                    for v in range(k):
                        for c in colours:
                            for c2 in colours:
                                if c != c2: s.add_clause([-R[u], -R[v], -Xv[u][c], -Xv[v][c2]])
                continue
        return True, (I, E, cv), it
