"""Design CELLS: pairwise product cells force grid-like factor hosting in the 'rest';
z-run (all m DFAs) should be free iff union-universal."""
import sys, random, time
from dfa import rand_dfa, pad, universal
from ssosolve import min_le

class Bld:
    def __init__(s):
        s.st = {}; s.let = {}; s.cols = {}; s.d = {}; s.col = {}
    def S(s, n):
        if n not in s.st: s.st[n] = len(s.st)
        return s.st[n]
    def L(s, n):
        if n not in s.let: s.let[n] = len(s.let)
        return s.let[n]
    def C(s, n):
        if n not in s.cols: s.cols[n] = len(s.cols)
        return s.cols[n]
    def F(s, q0):
        n = len(s.st)
        return dict(n=n, L=len(s.let), C=len(s.cols), d=s.d, col=[s.col[q] for q in range(n)], q0=q0)

def build(Bs, G, withz=True, rflag=False):
    b = Bld(); S, L, C, d, col = b.S, b.L, b.C, b.d, b.col
    m = len(Bs)
    q0 = S('q0'); col[q0] = {C('rho0')}
    racc = S('racc'); col[racc] = {C('acc')}
    beta = S('beta'); col[beta] = {C('gam')}
    d[(q0, L('nu_acc'))] = racc; d[(q0, L('nu_beta'))] = beta
    for i, B in enumerate(Bs):
        for p in range(B['S']):
            sp = S(('s', i, p)); col[sp] = {C(('sig', i, p))}
            d[(q0, L(('nus', i, p)))] = sp
    for i in range(m):
        for j in range(i + 1, m):
            for p in range(Bs[i]['S']):
                for q in range(Bs[j]['S']):
                    x = S(('x', i, j, p, q)); col[x] = {C('rho')}
                    d[(q0, L(('zeta', i, j, p, q)))] = x
                    for c in range(G):
                        d[(x, L(('c', c)))] = S(('x', i, j, Bs[i]['d'][(p, c)], Bs[j]['d'][(q, c)]))
                    d[(x, L(('pi', i)))] = S(('s', i, p)); d[(x, L(('pi', j)))] = S(('s', j, q))
                    d[(x, L('$'))] = racc if (p in Bs[i]['fin'] or q in Bs[j]['fin']) else beta
    if withz:
        z0 = S('z0'); z = S('z'); col[z0] = {C('rho')}; col[z] = {C('rho')}
        d[(q0, L('#'))] = z0
        for c in range(G):
            d[(z0, L(('c', c)))] = z; d[(z, L(('c', c)))] = z
        d[(z0, L('$'))] = racc; d[(z, L('$'))] = racc
        for i, B in enumerate(Bs):
            d[(z0, L(('pi', i)))] = S(('s', i, B['init']))
    return b.F(q0), b

def minimum(F, lo, hi):
    for k in range(lo, hi + 1):
        if min_le(F, k)[0]: return k
    return None

if __name__ == '__main__':
    seed, reps, m, maxs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed); G = 2
    for r in range(reps):
        Bs = [rand_dfa(rng, rng.randint(1, maxs), G, rng.choice([0.3, 0.5])) for _ in range(m)]
        u, w = universal(Bs, G)
        F, b = build(Bs, G, True); Fr, br = build(Bs, G, False)
        t = time.time()
        mr = minimum(Fr, 1, 60); mz = minimum(F, mr, 60)
        print(r, [B['S'] for B in Bs], 'univ', u, 'w', w, 'rest', mr, 'withz', mz, 'diff', mz - mr, '%.1fs' % (time.time() - t), flush=True)
