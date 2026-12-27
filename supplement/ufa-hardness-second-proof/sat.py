"""Two independent exact min-simulator SAT encodings (own code).
(1) APTA: prefix tree of the finite language L(F), nodes labelled by their (unique) colour; any DFA with k
    states consistent with it is an output simulator.  No filter lemma is used.  Symmetry breaking: a clique of
    pairwise *tree-inconsistent* nodes (some common suffix gives different labels) computed greedily on the
    tree itself is pinned to states 0..c-1.  Sound for any DFA.
(2) COVER: closed monochromatic covers (Lemma 2.1/2.3; Lean-checked in sso-hard).  Symmetry breaking with a
    clique of pairwise conflicting reached sets computed by own conflict code."""
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
from filt import post, syms_of, bad_pairs, sets_conflict
import itertools, sys, time

def apta(F, maxnodes=400000):
    nodes = [()]; sets = [frozenset(F['V0'])]; ch = [dict()]; lab = []
    i = 0
    while i < len(nodes):
        S = sets[i]
        cols = {F['col'][v] for v in S}; assert len(cols) == 1, 'not SSO'
        lab.append(next(iter(cols)))
        for y in sorted(syms_of(F, S), key=repr):
            T = post(F, S, y)
            if T:
                ch[i][y] = len(nodes); nodes.append(nodes[i] + (y,)); sets.append(T); ch.append(dict())
                if len(nodes) > maxnodes: raise RuntimeError('too big')
        i += 1
    return nodes, sets, ch, lab

def tree_inconsistent_clique(nodes, ch, lab, cap=10**9):
    """Compute for each node its 'signature' (suffix -> label map) by hashing; two nodes are inconsistent iff some
    common suffix gives different labels.  Greedy clique."""
    n = len(nodes)
    # suffix maps as frozensets of (suffix, label) can be large; compute pairwise via recursion with memo
    memo = {}
    def incons(a, b):
        if a == b: return False
        key = (a, b) if a < b else (b, a)
        if key in memo: return memo[key]
        r = lab[a] != lab[b]
        if not r:
            for y, ca in ch[a].items():
                cb = ch[b].get(y)
                if cb is not None and incons(ca, cb): r = True; break
        memo[key] = r
        return r
    # order: shallow first
    order = sorted(range(n), key=lambda x: len(nodes[x]))
    cl = []
    for x in order:
        if all(incons(x, y) for y in cl): cl.append(x)
        if len(cl) >= cap: break
    return cl, incons

def apta_sat(F, k, clique=True, timeout=None, verbose=False):
    nodes, sets, ch, lab = apta(F)
    n = len(nodes); Ys = sorted({y for c in ch for y in c}, key=repr); C = sorted(set(lab), key=repr)
    cid = {c: i for i, c in enumerate(C)}
    top = [0]
    def nv():
        top[0] += 1; return top[0]
    z = [[nv() for q in range(k)] for _ in range(n)]
    col = [[nv() for c in C] for q in range(k)]
    d = {(q, y, q2): nv() for q in range(k) for y in Ys for q2 in range(k)}
    cls = []
    for i in range(n):
        cls.append(z[i])
        for q in range(k):
            for q2 in range(q+1, k): cls.append([-z[i][q], -z[i][q2]])
            cls.append([-z[i][q], col[q][cid[lab[i]]]])
    for q in range(k):
        for a in range(len(C)):
            for b in range(a+1, len(C)): cls.append([-col[q][a], -col[q][b]])
        for y in Ys:
            for q2 in range(k):
                for q3 in range(q2+1, k): cls.append([-d[(q, y, q2)], -d[(q, y, q3)]])
    for i in range(n):
        for y, j in ch[i].items():
            for q in range(k):
                for q2 in range(k):
                    cls.append([-z[i][q], -z[j][q2], d[(q, y, q2)]])
                    cls.append([-z[i][q], -d[(q, y, q2)], z[j][q2]])
    cl = []
    if clique:
        cl, _ = tree_inconsistent_clique(nodes, ch, lab, cap=k+1)
        if len(cl) > k:
            return False, {'n': n, 'clique': len(cl), 'trivial': True}
        for idx, x in enumerate(cl): cls.append([z[x][idx]])
    else:
        cls.append([z[0][0]])
    s = Cadical153(bootstrap_with=cls)
    t0 = time.time(); r = s.solve(); s.delete()
    return r, {'n': n, 'clique': len(cl), 'time': round(time.time()-t0, 2), 'vars': top[0], 'clauses': len(cls)}

def cover_sat(F, k, sb_strings=None, reached_sets=None, verbose=False):
    """Closed monochromatic cover with k members (vertices restricted to reachable ones)."""
    if reached_sets is None:
        from filt import reached
        rs, _ = reached(F); reached_sets = list(rs)
    Rv = sorted(set().union(*reached_sets), key=repr)
    vid = {v: i for i, v in enumerate(Rv)}
    C = sorted({F['col'][v] for v in Rv}, key=repr); cid = {c: i for i, c in enumerate(C)}
    top = [0]
    def nv():
        top[0] += 1; return top[0]
    x = [[nv() for i in range(k)] for v in Rv]
    col = [[nv() for c in C] for i in range(k)]
    cls = []
    for i in range(k):
        cls += CardEnc.atmost([col[i][c] for c in range(len(C))], 1, top_id=top[0], encoding=EncType.pairwise).clauses
    for v in Rv:
        for i in range(k): cls.append([-x[vid[v]][i], col[i][cid[F['col'][v]]]])
    Ys = sorted({y for v in Rv for y in F['tr'].get(v, {})}, key=repr)
    e = {}
    for y in Ys:
        srcs = [v for v in Rv if F['tr'].get(v, {}).get(y)]
        if not srcs: continue
        for i in range(k):
            ev = [nv() for j in range(k)]; e[(i, y)] = ev
            for v in srcs:
                cls.append([-x[vid[v]][i]] + ev)
                for w in F['tr'][v][y]:
                    if w not in vid: continue
                    for j in range(k): cls.append([-x[vid[v]][i], -ev[j], x[vid[w]][j]])
    for v in F['V0']: cls.append([x[vid[v]][0]] if not sb_strings else [])
    cls = [c for c in cls if c]
    if sb_strings:
        # sb_strings: list of reached sets, pairwise conflicting, first must contain V0
        assert set(F['V0']) <= set(sb_strings[0])
        for i, S in enumerate(sb_strings):
            if i >= k: return False, {'trivial': True}
            for v in S: cls.append([x[vid[v]][i]])
    s = Cadical153(bootstrap_with=cls)
    t0 = time.time(); r = s.solve(); s.delete()
    return r, {'vars': top[0], 'clauses': len(cls), 'time': round(time.time()-t0, 2), 'nv': len(Rv)}

def greedy_clique(F, sets, first=None):
    """Greedy clique of pairwise conflicting reached sets (own conflict relation); starts with V(eps)."""
    from filt import bad_pairs, sets_conflict
    isb = bad_pairs(F)
    s0 = frozenset(F['V0'])
    order = [s0] + sorted([S for S in sets if S != s0], key=lambda S: (len(S), repr(sorted(S, key=repr))))
    cl = []
    for S in order:
        if all(sets_conflict(isb, S, X) for X in cl): cl.append(S)
    return cl
