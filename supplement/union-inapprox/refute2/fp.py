import sys, random, time
from r2 import *

def build_FP(P):
    l, L, Ns = P; r = len(Ns)
    smax = max(l, L-1, 1)
    Y = ['0','1','#','!'] + ['s%d' % i for i in range(1, smax+1)] + ['dl%d' % k for k in range(r)]
    col, D, init = {}, {}, set()
    def tr(v, a, w): D.setdefault((v, a), set()).add(w)
    for j in range(l+1): col[('t', j)] = ('d', j)
    for j in range(1, l+1):
        for i in range(1, j+1):
            for b in BITS: col[('m', i, b, j)] = ('d', j)
    for k, N in enumerate(Ns):
        for q in N.Q:
            for j in range(l+1): col[('nu', k, q, j)] = ('d', j)
            for j in range(L): col[('mu', k, q, j)] = ('e', j); col[('ze', k, q, j)] = ('e', j)
    for j in range(L): col[('w', j)] = ('e', j)
    for j in range(1, L):
        for i in range(1, j+1):
            for b in BITS: col[('n', i, b, j)] = ('e', j)
    col[('o', '0')] = 'beta0'; col[('o', '1')] = 'beta1'
    for k in range(r): col[('h', k)] = ('alpha', k)
    init.add(('t', 0))
    for k, N in enumerate(Ns):
        for q in N.I: init.add(('nu', k, q, 0))
    # A1
    for j in range(l):
        for b in BITS:
            tr(('t', j), b, ('t', j+1)); tr(('t', j), b, ('m', j+1, b, j+1))
    for k in range(r): tr(('t', 0), 'dl%d' % k, ('h', k))
    tr(('t', l), '#', ('w', 0))
    # A2
    for j in range(1, l+1):
        for i in range(1, j+1):
            for b in BITS:
                if j < l:
                    for b2 in BITS: tr(('m', i, b, j), b2, ('m', i, b, j+1))
                tr(('m', i, b, j), 's%d' % i, ('o', b))
    for k, N in enumerate(Ns):
        for q in N.Q:
            for j in range(l):
                for b in BITS:
                    for q2 in N.D.get((q, b), ()): tr(('nu', k, q, j), b, ('nu', k, q2, j+1))
            for q2 in N.D.get((q, '#'), ()):
                tr(('nu', k, q, l), '#', ('mu', k, q2, 0)); tr(('nu', k, q, l), '#', ('ze', k, q2, 0))
            for j in range(L):
                for b in BITS:
                    if j < L-1:
                        for q2 in N.D.get((q, b), ()): tr(('mu', k, q, j), b, ('mu', k, q2, j+1))
                    else:
                        if N.D.get((q, b), set()) & N.F: tr(('mu', k, q, j), b, ('h', k))
                if j < L-1:
                    for b in BITS: tr(('ze', k, q, j), b, ('ze', k, q, j+1))
                tr(('ze', k, q, j), '!', ('ze', k, q, 0)); tr(('ze', k, q, j), '!', ('mu', k, q, 0))
    for j in range(L):
        if j < L-1:
            for b in BITS: tr(('w', j), b, ('w', j+1)); tr(('w', j), b, ('n', j+1, b, j+1))
        tr(('w', j), '!', ('w', 0))
    for j in range(1, L):
        for i in range(1, j+1):
            for b in BITS:
                if j < L-1:
                    for b2 in BITS: tr(('n', i, b, j), b2, ('n', i, b, j+1))
                tr(('n', i, b, j), 's%d' % i, ('o', b))
    return dict(col=col, init=frozenset(init), D=D, Y=Y)

seed, n = int(sys.argv[1]), int(sys.argv[2])
rnd = random.Random(seed)
cnt = {'ok': 0, 'skip': 0}
for it in range(n):
    l = rnd.choice([1, 2, 3]); L = rnd.choice([1, 2]); r = rnd.choice([2, 3])
    P = random_box(l, L, r, rnd, rnd.choice(['rand', 'table', 'mix']))
    U, X, A = table(P)
    tau, g = tau_sat(U, X, A, r)
    F = build_FP(P)
    pred = (2**(l+1) + 1 + r) + tau * (2**L - 1)
    st, cols, trn = det(F)
    if len(st) > 2500: cnt['skip'] += 1; continue
    inc = incompat_pairs(cols, trn, F['Y']); C = greedy_clique(len(st), inc)
    s1 = sim_sat(cols, trn, F['Y'], pred, C)
    s0 = sim_sat(cols, trn, F['Y'], pred-1, C) if len(C) <= pred-1 else False
    print(it, 'l,L,r,tau', l, L, r, tau, 'pred', pred, '#info', len(st), 'clique', len(C), 'SAT@pred', s1, 'SAT@pred-1', s0, flush=True)
    if not s1 or s0:
        print('COUNTEREXAMPLE'); sys.exit(1)
    cnt['ok'] += 1
print('ALL OK', cnt)
