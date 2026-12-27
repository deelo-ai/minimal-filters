#!/usr/bin/env python3
"""thmb_indep.py + sound symmetry breaking: a clique of pairwise-incompatible spec strings
(incompatibility computed directly from the spec tree: some common extension gets different
singleton outputs) must occupy distinct DFA states, so we pin them to states 0..c-1.
usage: thmb_sb.py m D fam1,fam2,...   or   thmb_sb.py m D rand N seed"""
import sys, random, itertools, time
args = sys.argv[1:]
sys.argv = ['x', args[0], args[1], 'all']
import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'thmb_indep.py')).read().replace('\nmain()\n', '\n'))
from pysat.solvers import Cadical153

def incompat_matrix(nodes, edges, cols):
    ch = {}
    for (u, y, c) in edges: ch.setdefault(u, {})[y] = c
    memo = {}
    def inc(u, v):
        if u > v: u, v = v, u
        if (u, v) in memo: return memo[u, v]
        r = cols[u] != cols[v]
        if not r:
            cu, cv = ch.get(u, {}), ch.get(v, {})
            for y in cu:
                if y in cv and inc(cu[y], cv[y]): r = True; break
        memo[u, v] = r; return r
    return inc

def clique(nodes, edges, cols, tries=30, seed=0):
    inc = incompat_matrix(nodes, edges, cols)
    ch = {u for (u, y, c) in edges}
    internal = sorted(ch | {0})
    R = random.Random(seed); best = []
    for t in range(tries):
        order = internal[:]; R.shuffle(order)
        C = []
        for u in order:
            if all(inc(u, w) for w in C): C.append(u)
        if len(C) > len(best): best = C
    return best, internal

def has_sim_sb(nodes, edges, cols, obs, k, C):
    if len(C) > k: return False
    children = {}
    for (u, y, c) in edges: children.setdefault(u, []).append((y, c))
    internal = [u for u in range(len(nodes)) if u in children or u == 0]
    top = [0]
    def nv():
        top[0] += 1; return top[0]
    s = {(u, q): nv() for u in internal for q in range(k)}
    CC = ['g', 0, 1]
    colv = {(q, c): nv() for q in range(k) for c in CC}
    d = {}; sol = Cadical153(); add = sol.add_clause
    for q in range(k):
        add([colv[q, c] for c in CC])
        for a, b in itertools.combinations(CC, 2): add([-colv[q, a], -colv[q, b]])
    for u in internal:
        add([s[u, q] for q in range(k)])
        for a, b in itertools.combinations(range(k), 2): add([-s[u, a], -s[u, b]])
        for q in range(k): add([-s[u, q], colv[q, cols[u]]])
    for i, u in enumerate(C): add([s[u, i]])   # pinned clique (root need not be pinned)
    yi = {y: i for i, y in enumerate(obs)}
    for (u, y, c) in edges:
        for q in range(k):
            for q2 in range(k):
                if (q, yi[y], q2) not in d: d[q, yi[y], q2] = nv()
        if c in children:
            for q in range(k):
                for q2 in range(k): add([-s[u, q], -s[c, q2], d[q, yi[y], q2]])
        else:
            for q in range(k):
                lits = [-s[u, q]]
                for q2 in range(k):
                    a = nv(); lits.append(a); add([-a, d[q, yi[y], q2]]); add([-a, colv[q2, cols[c]]])
                add(lits)
    groups = {}
    for (q, y, q2), v in d.items(): groups.setdefault((q, y), []).append(v)
    for g in groups.values():
        for a, b in itertools.combinations(g, 2): add([-a, -b])
    r = sol.solve(); sol.delete(); return r

m, D = int(args[0]), int(args[1])
T = 2 ** (D + 1) - 1; P = sum(3 ** t for t in range(m + 1))
pats = list(itertools.product(SYM, repeat=m))
if args[2] == 'rand':
    R = random.Random(int(args[4])); fams = [R.sample(pats, R.randint(1, min(6, len(pats)))) for _ in range(int(args[3]))]
else:
    fams = [[tuple(None if c == '*' else int(c) for c in s) for s in args[2].split(',')]]
print(f'm={m} D={D} T={T} P_max={P} threshold={P+1<T}', flush=True)
bad = 0
for fam in fams:
    h = min_hit(fam, m); nodes, edges, cols, obs = spec_tree(fam, m, D)
    C, internal = clique(nodes, edges, cols)
    lo, hi = h * T + 3, h * T + P + 2
    t = time.time()
    up = has_sim_sb(nodes, edges, cols, obs, hi, C)
    below = has_sim_sb(nodes, edges, cols, obs, lo - 1, C)
    # exact min by downward search from hi
    k = hi
    while k > lo and has_sim_sb(nodes, edges, cols, obs, k - 1, C): k -= 1
    ok = up and not below
    if P + 1 < T: ok = ok and (k > (h - 1) * T + P + 2)
    fs = ["".join("*" if c is None else str(c) for c in p) for p in fam]
    print(f'fam={fs} h={h} clique={len(C)} sim(hT+P_max+2={hi})={up} sim(hT+2={lo-1})={below} min={k} {time.time()-t:.1f}s {"OK" if ok else "FAIL"}', flush=True)
    bad += not ok
print('failures', bad)
