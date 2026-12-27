#!/usr/bin/env python3
"""Independent check (refuter 2) of Theorem B bounds  h*T+3 <= min(F_N) <= h*T+P_max+2
and the threshold equivalence, by EXACT minimisation of a deterministic output simulator.

No cover lemma is used: we build the specification (L, out) of F_N as a finite tree of strings
(F_N is acyclic), simulate F_N's union semantics on vertex sets literally from the rules in
ThmBDefs.lean / sso-upper README.md Sec.3, and SAT-encode "a deterministic (partial) filter with
<= k states, every string of L defined, output subset of out(s)".
usage: thmb_indep.py m D mode [nsample seed]
  mode = all  : every nonempty family F subset {0,1,*}^m (N = per-pattern chain NFA, nondeterministic)
  mode = rand : nsample random families
"""
import sys, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

SYM = [0, 1, None]

def nfa_of(fam, m):
    # nondeterministic union of chains: state (j, pos); plus a shared junk branch to make it messy
    init = {('c', j, 0) for j in range(len(fam))}
    def delta(q, x):
        _, j, t = q
        if t < m and fam[j][t] == x: return {('c', j, t + 1)}
        return set()
    fin = {('c', j, m) for j in range(len(fam))}
    return init, delta, fin

def reach_step(S, y, m, D, delta, fin):
    out = set()
    for u in S:
        k = u[0]
        if k == 'clk':
            t = u[1]
            if y[0] == 's' and t < m: out.add(('clk', t + 1))
            if y == ('hash',) and t == m: out.add(('lam', 0))
            if y == ('K',) and t <= m: out.add(('sink', 1))
        elif k == 'z':
            t, q = u[1], u[2]
            if y[0] == 's' and t < m:
                for q2 in delta(q, y[1]):
                    out.add(('z', t + 1, q2))
                    if y[1] is not None: out.add(('tok', t + 1, q2, t, y[1]))
        elif k == 'tok':
            t, q, i, a = u[1:]
            if y[0] == 's' and t < m:
                for q2 in delta(q, y[1]): out.add(('tok', t + 1, q2, i, a))
            if y == ('hash',) and t == m and q in fin: out.add(('lit', 0, i, a))
        elif k == 'lit':
            e, i, b = u[1:]
            if y[0] == 's' and y[1] is not None and e < D: out.add(('lit', e + 1, i, b))
            if y == ('q', i): out.add(('sink', b))
        elif k == 'lam':
            e = u[1]
            if y[0] == 's' and y[1] is not None and e < D:
                out.add(('lam', e + 1)); out.add(('reg', e + 1, e, y[1]))
            if y == ('K',): out.add(('sink', 0))
            if y[0] == 'kap': out.add(('sink', 1 if y[1] == e else 0))
        elif k == 'reg':
            e, j, c = u[1:]
            if y[0] == 's' and y[1] is not None and e < D: out.add(('reg', e + 1, j, c))
            if y == ('rho', j): out.add(('sink', c))
    return frozenset(out)

def col(u): return u[1] if u[0] == 'sink' else 'g'

def spec_tree(fam, m, D):
    init, delta, fin = nfa_of(fam, m)
    obs = [('s', x) for x in SYM] + [('hash',), ('K',)] + [('q', i) for i in range(m)] + \
          [('rho', j) for j in range(D)] + [('kap', e) for e in range(D + 1)]
    S0 = frozenset({('clk', 0)} | {('z', 0, q) for q in init})
    nodes = [S0]; edges = []  # (parent, obs, child)
    colours = []
    stack = [0]
    while stack:
        u = stack.pop(); S = nodes[u]
        cs = {col(v) for v in S}; assert len(cs) == 1, ('not SSO', S)  # SSO check
        for y in obs:
            S2 = reach_step(S, y, m, D, delta, fin)
            if S2:
                nodes.append(S2); c = len(nodes) - 1; edges.append((u, y, c)); stack.append(c)
    cols = [next(iter({col(v) for v in S})) for S in nodes]
    return nodes, edges, cols, obs

def min_hit(fam, m):
    pts = list(itertools.product([0, 1], repeat=m))
    hits = lambda s, p: all(c is None or c == a for a, c in zip(s, p))
    for h in range(1, len(pts) + 1):
        for H in itertools.combinations(pts, h):
            if all(any(hits(s, p) for s in H) for p in fam): return h
    raise Exception

def has_sim(nodes, edges, cols, obs, k):
    if k < 1: return False
    children = {}
    for (u, y, c) in edges: children.setdefault(u, []).append((y, c))
    internal = [u for u in range(len(nodes)) if u in children or u == 0]
    idx = {}
    top = [0]
    def nv():
        top[0] += 1; return top[0]
    s = {}
    for u in internal:
        for q in range(k): s[u, q] = nv()
    C = ['g', 0, 1]
    colv = {(q, c): nv() for q in range(k) for c in C}
    d = {}
    e = {}
    sol = Cadical153()
    add = sol.add_clause
    for q in range(k):
        add([colv[q, c] for c in C])
        for a, b in itertools.combinations(C, 2): add([-colv[q, a], -colv[q, b]])
    for u in internal:
        add([s[u, q] for q in range(k)])
        for a, b in itertools.combinations(range(k), 2): add([-s[u, a], -s[u, b]])
        for q in range(k): add([-s[u, q], colv[q, cols[u]]])
    add([s[0, 0]])
    yi = {y: i for i, y in enumerate(obs)}
    need_sink = set()
    for (u, y, c) in edges:
        if c in children:  # internal child
            for q in range(k):
                for q2 in range(k):
                    key = (q, yi[y], q2)
                    if key not in d: d[key] = nv()
                    add([-s[u, q], -s[c, q2], d[key]])
        else:  # leaf child: only its colour matters; target is some state of that colour
            for q in range(k):
                for q2 in range(k):
                    key = (q, yi[y], q2)
                    if key not in d: d[key] = nv()
                # s[u,q] -> OR_q2 (d[q,y,q2] & col[q2]=cols[c])
                lits = [-s[u, q]]
                for q2 in range(k):
                    a = nv(); lits.append(a)
                    add([-a, d[q, yi[y], q2]]); add([-a, colv[q2, cols[c]]])
                add(lits)
    # determinism: at most one target per (q, y)
    groups = {}
    for (q, y, q2), v in d.items(): groups.setdefault((q, y), []).append(v)
    for g in groups.values():
        for a, b in itertools.combinations(g, 2): add([-a, -b])
    r = sol.solve(); sol.delete(); return r

def min_sim(nodes, edges, cols, obs, lo, hi):
    # exact min; assumes has_sim(hi)
    assert has_sim(nodes, edges, cols, obs, hi), 'upper bound fails!'
    if has_sim(nodes, edges, cols, obs, lo - 1):
        return ('LOWER_BOUND_VIOLATED', lo - 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if has_sim(nodes, edges, cols, obs, mid): hi = mid
        else: lo = mid + 1
    return lo

def main():
    m, D, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    T = 2 ** (D + 1) - 1; P = sum(3 ** t for t in range(m + 1))
    pats = list(itertools.product(SYM, repeat=m))
    if mode == 'all':
        fams = [list(c) for r in range(1, len(pats) + 1) for c in itertools.combinations(pats, r)]
    else:
        ns, seed = int(sys.argv[4]), int(sys.argv[5]); R = random.Random(seed)
        fams = []
        for _ in range(ns):
            r = R.randint(1, min(len(pats), 6)); fams.append(R.sample(pats, r))
    thr = P + 1 < T
    print(f'm={m} D={D} T={T} P_max={P} threshold_regime={thr} families={len(fams)}', flush=True)
    bad = 0
    for fam in fams:
        h = min_hit(fam, m)
        nodes, edges, cols, obs = spec_tree(fam, m, D)
        lo, hi = h * T + 3, h * T + P + 2
        mn = min_sim(nodes, edges, cols, obs, lo, hi)
        ok = isinstance(mn, int) and lo <= mn <= hi
        line = f'fam={["".join("*" if c is None else str(c) for c in p) for p in fam]} h={h} min={mn} bounds=[{lo},{hi}] P={mn - h*T - 2 if ok else "?"} nodes={len(nodes)}'
        if thr and ok:
            # threshold equivalence at K = h-1 and K = h
            for K in (h - 1, h):
                lhs = h <= K; rhs = mn <= K * T + P + 2
                if lhs != rhs: ok = False; line += f' THRESHOLD_FAIL K={K}'
        print(line + (' OK' if ok else ' FAIL'), flush=True)
        bad += not ok
    print('failures', bad)

main()
