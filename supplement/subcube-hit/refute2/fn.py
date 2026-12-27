"""Own implementation of the Theorem-B filter F_N, written from the text of PROOFS.md section 2."""
import itertools
from lib import Filt

def chain_nfa(fam, m):
    """NFA = disjoint union of one chain per pattern (nondeterministic: shared initial choice)."""
    states = [('I',)]; trans = {}; fin = set(); level = {('I',): 0}
    for k, p in enumerate(fam):
        prev = ('I',)
        for i, a in enumerate(p):
            nxt = ('c', k, i + 1); level[nxt] = i + 1
            trans.setdefault((prev, a), set()).add(nxt); prev = nxt
        fin.add(prev)
    return {('I',)}, trans, fin, level

def build(fam, m, n, nfa=None):
    init, trans, fin, level = nfa if nfa else chain_nfa(fam, m)
    ids = {}
    def v(x):
        if x not in ids: ids[x] = len(ids)
        return ids[x]
    E = {}
    def e(a, y, b): E.setdefault((v(a), y), set()).add(v(b))
    Y = ['0', '1', '*', '#', 'K'] + ['q%d' % i for i in range(1, m + 1)] + ['rho%d' % j for j in range(1, n + 1)] + ['kap%d' % j for j in range(n + 1)]
    for t in range(m):
        for a in '01*': e(('clk', t), a, ('clk', t + 1))
    e(('clk', m), '#', ('lam', 0))
    for t in range(m + 1): e(('clk', t), 'K', ('o', 1))
    Nst = set(level)
    for (q, a), qs in trans.items():
        for q2 in qs:
            e(('z', q), a, ('z', q2))
            if a in '01': e(('z', q), a, ('tok', q2, level[q2], a))
    # tokens
    for q in Nst:
        for i in range(1, level[q] + 1):
            for b in '01':
                for a in '01*':
                    for q2 in trans.get((q, a), ()): e(('tok', q, i, b), a, ('tok', q2, i, b))
                if q in fin: e(('tok', q, i, b), '#', ('l', 0, i, b))
    for d in range(n + 1):
        for i in range(1, m + 1):
            for b in '01':
                e(('l', d, i, b), 'q%d' % i, ('o', int(b)))
                if d < n:
                    for c in '01': e(('l', d, i, b), c, ('l', d + 1, i, b))
        if d < n:
            for c in '01':
                e(('lam', d), c, ('lam', d + 1)); e(('lam', d), c, ('reg', d + 1, d + 1, c))
        e(('lam', d), 'K', ('o', 0))
        for d2 in range(n + 1): e(('lam', d), 'kap%d' % d2, ('o', 1 if d2 == d else 0))
        for j in range(1, d + 1):
            for c in '01':
                e(('reg', d, j, c), 'rho%d' % j, ('o', int(c)))
                if d < n:
                    for c2 in '01': e(('reg', d, j, c), c2, ('reg', d + 1, j, c))
    v(('o', 0)); v(('o', 1))
    col = ['g'] * len(ids); col[ids[('o', 0)]] = 'b0'; col[ids[('o', 1)]] = 'b1'
    V0 = [v(('clk', 0))] + [v(('z', q)) for q in init]
    return Filt(len(ids), Y, E, col, V0), ids

def cons(p, s): return all(a == '*' or a == b for a, b in zip(p, s))
def hnum(fam, m):
    pts = [''.join(t) for t in itertools.product('01', repeat=m)]
    for h in range(len(pts) + 1):
        for S in itertools.combinations(pts, h):
            if all(any(cons(p, s) for s in S) for p in fam): return h
