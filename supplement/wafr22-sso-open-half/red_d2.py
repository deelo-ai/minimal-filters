"""Design D2 (SSO candidate). See notes."""
import sys, random, time
from dfa import rand_dfa, pad, universal
from ssosolve import min_le, check

def build(Bs, G):
    # Bs over alphabet range(G) (already padded if desired)
    m = len(Bs)
    st = {}
    def S(name):
        if name not in st: st[name] = len(st)
        return st[name]
    let = {}
    def Lt(name):
        if name not in let: let[name] = len(let)
        return let[name]
    cols = {}
    def Cc(name):
        if name not in cols: cols[name] = len(cols)
        return cols[name]
    d = {}; col = {}
    q0 = S('q0'); col[q0] = {Cc('rho')}
    z0 = S('z0'); z = S('z'); racc = S('racc'); beta = S('beta')
    col[z0] = {Cc('rho')}; col[z] = {Cc('rho')}; col[racc] = {Cc('acc')}; col[beta] = {Cc('gam')}
    d[(q0, Lt('#'))] = z0
    d[(q0, Lt('$'))] = beta
    d[(q0, Lt('nu_acc'))] = racc
    for c in range(G):
        d[(z0, Lt(('c', c)))] = z; d[(z, Lt(('c', c)))] = z
    d[(z0, Lt('$'))] = racc; d[(z, Lt('$'))] = racc
    for i, B in enumerate(Bs):
        d[(z0, Lt(('pi', i)))] = S(('s', i, B['init']))
        for p in range(B['S']):
            r = S(('r', i, p)); s = S(('s', i, p))
            col[r] = {Cc('rho')}; col[s] = {Cc(('sig', i, p))}
            d[(q0, Lt(('nu', i, p)))] = r
            for c in range(G):
                d[(r, Lt(('c', c)))] = S(('r', i, B['d'][(p, c)]))
            d[(r, Lt(('pi', i)))] = s
            d[(r, Lt('$'))] = racc if p in B['fin'] else beta
    n = len(st)
    F = dict(n=n, L=len(let), C=len(cols), d=d, col=[col[q] for q in range(n)], q0=q0)
    k = 3 + 2 * sum(B['S'] for B in Bs)
    return F, k, st, let

if __name__ == '__main__':
    seed, reps, padf, maxst = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == 'pad', int(sys.argv[4])
    rng = random.Random(seed); G = 2; stats = {}
    for r in range(reps):
        while True:
            Bs = [rand_dfa(rng, rng.choice([1, 2]), G, rng.choice([0.3, 0.5, 0.7])) for _ in range(2)]
            if sum(B['S'] for B in Bs) <= maxst: break
        u, w = universal(Bs, G)
        Bp = [pad(B, G) for B in Bs] if padf else Bs
        F, k, st, let = build(Bp, G + 1 if padf else G)
        t = time.time()
        a = min_le(F, k)[0]; b = min_le(F, k - 1)[0]
        key = (u, a, b); stats[key] = stats.get(key, 0) + 1
        print(r, [B['S'] for B in Bs], 'univ', u, 'w', w, 'sso<=k', a, 'sso<=k-1', b, 'k', k, '%.1fs' % (time.time() - t), flush=True)
    print('SUMMARY', stats)
