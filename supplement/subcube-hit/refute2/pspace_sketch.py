"""Sanity check of the observation that Theorem B's trie amplifier + a DFA-product prefix gives PSPACE-hardness
(h = 2^r - 1 + [intersection nonempty]).  Small instances only; lower bound by SAT, upper bound by explicit cover."""
import sys, itertools, time
from lib import *
def build(dfas, Sig, n):
    r = len(dfas); ids = {}; E = {}
    v = lambda x: ids.setdefault(x, len(ids))
    def e(a, y, b): E.setdefault((v(a), y), set()).add(v(b))
    Y = list(Sig) + ['g', '0', '1', '#', 'K'] + ['q%d' % i for i in range(1, r + 1)] + ['rho%d' % j for j in range(1, n + 1)] + ['kap%d' % j for j in range(n + 1)]
    V0 = [v('clk')]
    for a in Sig + ['g', '0', '1']: e('clk', a, 'clk')
    e('clk', '#', ('lam', 0)); e('clk', 'K', ('o', 1))
    for i, (ns, de, s0, acc) in enumerate(dfas, 1):
        V0.append(v(('D', i, s0)))
        for q in range(ns):
            for a in Sig: e(('D', i, q), a, ('D', i, de[(q, a)]))
            e(('D', i, q), '#', ('l', 0, i, '1' if q in acc else '0'))
    # generator: g then r bits; emits all profiles except 1^r
    V0 = V0; 
    for i, (ns, de, s0, acc) in enumerate(dfas, 1): pass
    e('clk', 'g', 'clk')
    # ctrl(t,f): from any initial? put ctrl(0,0) reachable only after 'g' from a vertex in V0: use clk? clk is shared; add start vertex
    V0.append(v('gs')); e('gs', 'g', ('ctrl', 0, 0))
    for t in range(r):
        for f in (0, 1):
            for b in '01':
                f2 = f | (b == '0')
                e(('ctrl', t, f), b, ('ctrl', t + 1, f2)); e(('ctrl', t, f), b, ('tok', t + 1, t + 1, b, f2))
    for i in range(1, r + 1):
        for t in range(i, r + 1):
            for b in '01':
                for f in (0, 1):
                    if t < r:
                        for b2 in '01': e(('tok', i, t, b, f), b2, ('tok', i, t + 1, b, f | (b2 == '0')))
                    elif f: e(('tok', i, t, b, f), '#', ('l', 0, i, b))
    for d in range(n + 1):
        for i in range(1, r + 1):
            for b in '01':
                e(('l', d, i, b), 'q%d' % i, ('o', int(b)))
                if d < n:
                    for c in '01': e(('l', d, i, b), c, ('l', d + 1, i, b))
        if d < n:
            for c in '01': e(('lam', d), c, ('lam', d + 1)); e(('lam', d), c, ('reg', d + 1, d + 1, c))
        e(('lam', d), 'K', ('o', 0))
        for d2 in range(n + 1): e(('lam', d), 'kap%d' % d2, ('o', 1 if d2 == d else 0))
        for j in range(1, d + 1):
            for c in '01':
                e(('reg', d, j, c), 'rho%d' % j, ('o', int(c)))
                if d < n:
                    for c2 in '01': e(('reg', d, j, c), c2, ('reg', d + 1, j, c))
    v(('o', 0)); v(('o', 1)); col = ['g'] * len(ids); col[ids[('o', 0)]] = 'b0'; col[ids[('o', 1)]] = 'b1'
    return Filt(len(ids), Y, E, col, V0), ids
# two unary DFAs: L1 = a^{even}, L2 = a^{odd}-> empty intersection ; L2' = a^{0 mod 3} -> nonempty
D_even = (2, {(0, 'a'): 1, (1, 'a'): 0}, 0, {0})
D_odd = (2, {(0, 'a'): 1, (1, 'a'): 0}, 0, {1})
D_3 = (3, {(0, 'a'): 1, (1, 'a'): 2, (2, 'a'): 0}, 0, {0})
n = int(sys.argv[1]); T = 2 ** (n + 1) - 1
for name, dfas, nonempty in (('even&odd', [D_even, D_odd], 0), ('even&mod3', [D_even, D_3], 1)):
    F, ids = build(dfas, ['a'], n); order, tr = det(F)
    for C in order: cell_label(F, C, 'sso')
    h = 2 ** len(dfas) - 1 + nonempty; t0 = time.time()
    low = sim_sat(F, h * T + 2)
    k = h * T + 3
    while not sim_sat(F, k): k += 1
    print(name, 'h(expected)', h, 'T', T, 'cells', len(order), 'SAT(hT+2)', low, 'min', k, 'prefix-excess P', k - h * T - 2, '%.1fs' % (time.time() - t0), flush=True)
