"""sso-upper Theorem B construction F_N, re-implemented from the text of subcube-hit/README.md Sec. 3.
N is given as an NFA over {0,1,*} accepting patterns of length exactly m (layered)."""
from filt import mk, add_v, add_e
import itertools

def trie_dfa(fam, m):
    """Layered DFA (trie) for a finite family of length-m patterns. States = prefixes."""
    Q = set(); delta = {}
    for p in fam:
        for i in range(m + 1): Q.add(p[:i])
        for i in range(m): delta.setdefault((p[:i], p[i]), set()).add(p[:i+1])
    return {'Q': Q, 'I': {''}, 'd': delta, 'Fin': set(fam), 'lev': {q: len(q) for q in Q}}

def union_nfa(fams, m):
    """Disjoint union of trie DFAs (an NFA, ambiguous if a pattern is in two of the families)."""
    Q = set(); delta = {}; I = set(); Fin = set(); lev = {}
    for c, fam in enumerate(fams):
        D = trie_dfa(fam, m)
        for q in D['Q']: Q.add((c, q)); lev[(c, q)] = len(q)
        for (q, s), ws in D['d'].items(): delta.setdefault(((c, q), s), set()).update({(c, w) for w in ws})
        I.add((c, '')); Fin |= {(c, q) for q in D['Fin']}
    return {'Q': Q, 'I': I, 'd': delta, 'Fin': Fin, 'lev': lev}

def build_FN(N, m, n1):
    F = mk(); g = 'g'
    add_v(F, 'o0', 'b0'); add_v(F, 'o1', 'b1')
    for t in range(m + 1): add_v(F, ('clk', t), g)
    for t in range(m):
        for s in '01*': add_e(F, ('clk', t), s, ('clk', t+1))
    for q in N['Q']: add_v(F, ('z', q), g)
    for q in N['Q']:
        for i in range(1, m + 1):
            for a in '01': add_v(F, ('tok', q, i, a), g)
    for e in range(n1 + 1):
        add_v(F, ('lam', e), g)
        for i in range(1, m + 1):
            for b in '01': add_v(F, ('lit', e, i, b), g)
        for j in range(1, e + 1):
            for c in '01': add_v(F, ('reg', e, j, c), g)
    add_e(F, ('clk', m), '#', ('lam', 0))
    for t in range(m + 1): add_e(F, ('clk', t), 'K', 'o1')
    for (q, s), ws in N['d'].items():
        for q2 in ws:
            add_e(F, ('z', q), s, ('z', q2))
            i = N['lev'][q2]
            if s in '01': add_e(F, ('z', q), s, ('tok', q2, i, s))
            for i0 in range(1, m + 1):
                for a in '01':
                    if i0 <= N['lev'][q]:  # token tok(q,i0,a) exists only after position i0
                        add_e(F, ('tok', q, i0, a), s, ('tok', q2, i0, a))
    for q in N['Fin']:
        for i in range(1, m + 1):
            for a in '01': add_e(F, ('tok', q, i, a), '#', ('lit', 0, i, a))
    for e in range(n1 + 1):
        for i in range(1, m + 1):
            for b in '01':
                if e < n1:
                    for c in '01': add_e(F, ('lit', e, i, b), c, ('lit', e+1, i, b))
                add_e(F, ('lit', e, i, b), ('q', i), 'o' + b)
        if e < n1:
            for c in '01':
                add_e(F, ('lam', e), c, ('lam', e+1)); add_e(F, ('lam', e), c, ('reg', e+1, e+1, c))
        add_e(F, ('lam', e), 'K', 'o0')
        for e2 in range(n1 + 1): add_e(F, ('lam', e), ('kap', e2), 'o1' if e2 == e else 'o0')
        for j in range(1, e + 1):
            for c in '01':
                if e < n1:
                    for c2 in '01': add_e(F, ('reg', e, j, c), c2, ('reg', e+1, j, c))
                add_e(F, ('reg', e, j, c), ('rho', j), 'o' + c)
    F['V0'] = [('clk', 0)] + [('z', q) for q in N['I']]
    spine = {('clk', t) for t in range(m + 1)} | {('lam', e) for e in range(n1 + 1)} | {'o0', 'o1'}
    return F, spine

def hit_number(fam, m):
    pts = [''.join(p) for p in itertools.product('01', repeat=m)]
    hits = lambda s, p: all(pc == '*' or pc == sc for sc, pc in zip(s, p))
    for h in range(1, len(pts) + 1):
        for H in itertools.combinations(pts, h):
            if all(any(hits(s, p) for s in H) for p in fam): return h
    return None

def cii(F, F1, F0):
    """Theorem C(ii): all old vertices colour 0, new O1 (colour 1), O0 (colour 0), f -$-> O1/O0."""
    G = mk()
    for v in F['col']: add_v(G, v, 0)
    add_v(G, 'O1', 1); add_v(G, 'O0', 0)
    for v, d in F['tr'].items():
        for y, ws in d.items():
            for w in ws: add_e(G, v, y, w)
    for f in F1: add_e(G, f, '$', 'O1')
    for f in F0: add_e(G, f, '$', 'O0')
    G['V0'] = list(F['V0'])
    return G

def build_FN_single(fam, m, n1):
    """Variant with ONE initial vertex: clock and DFA state merged into c(t,q); the trie DFA is completed
    with a dead state per level.  Same specification as build_FN (checked by joint subset construction)."""
    D = trie_dfa(fam, m)
    F, spine = build_FN(D, m, n1)
    G = mk()
    keep = lambda v: not (isinstance(v, tuple) and v[0] in ('clk', 'z'))
    for v, c in F['col'].items():
        if keep(v): add_v(G, v, c)
    for v, d in F['tr'].items():
        if not keep(v): continue
        for y, ws in d.items():
            for w in ws: add_e(G, v, y, w)
    def dstep(q, s):
        if q is None: return None
        nxt = q + s
        return nxt if nxt in D['Q'] else None
    # build c(t,q) reachable
    frontier = [(0, '')]; seen = set(frontier)
    for (t, q) in frontier: pass
    i = 0
    while i < len(frontier):
        t, q = frontier[i]; i += 1
        add_v(G, ('c', t, q), 'g')
        if t < m:
            for s in '01*':
                q2 = dstep(q, s)
                if (t+1, q2) not in seen: seen.add((t+1, q2)); frontier.append((t+1, q2))
    for (t, q) in frontier:
        add_e(G, ('c', t, q), 'K', 'o1')
        if t == m: add_e(G, ('c', t, q), '#', ('lam', 0))
        else:
            for s in '01*':
                q2 = dstep(q, s); add_e(G, ('c', t, q), s, ('c', t+1, q2))
                if q2 is not None and s in '01': add_e(G, ('c', t, q), s, ('tok', q2, t+1, s))
    G['V0'] = [('c', 0, '')]
    spineG = {('c', t, q) for (t, q) in frontier} | {('lam', e) for e in range(n1 + 1)} | {'o0', 'o1'}
    return G, spineG, F
