"""Theorem A reduction: union-universality -> fm(df->sso_L) under R1 (SSO demanded on L(F) only)."""
import sys, random, time
from dfa import rand_dfa, pad, universal
from red_cells import Bld
from ssosolve import min_le
from fooling import verify, hint_clauses

def prep(A, G):
    """pad A over G letters (+e = G), add start o (index S), dead pair; letter omega = G+1."""
    B = pad(A, G)            # states 0..2S-1, letters 0..G
    n = B['S']; o = n; d0 = n + 1; d1 = n + 2; om = G + 1
    d = dict(B['d'])
    for a in range(G + 1):
        d[(o, a)] = d0
        d[(d0, a)] = d1 if a == G else d0
        d[(d1, a)] = d0 if a == G else d1
    d[(o, om)] = B['init']
    for p in range(n): d[(p, om)] = d0
    d[(d0, om)] = d0; d[(d1, om)] = d0      # omega resets the dead parity
    return dict(S=n + 3, d=d, fin=set(B['fin']) | {o}, init=o, winit=B['init'])   # o is final

def build(As, G):
    Bs = [prep(A, G) for A in As]
    Sig = G + 2   # letters 0..G-1, e=G, omega=G+1
    b = Bld(); S, L, C, d, col = b.S, b.L, b.C, b.d, b.col
    rho = C('rho')
    q0 = S('q0'); col[q0] = {rho}
    z0 = S('z0'); zs = S('z*'); zd = S('z$'); racc = S('racc'); beta = S('beta'); dd = S('d')
    col[z0] = {rho}; col[zs] = {rho}; col[zd] = {C('acc')}; col[racc] = {C('acc')}; col[beta] = {C('gam')}; col[dd] = {C('bot')}
    d[(q0, L('#'))] = z0; d[(q0, L('nu_acc'))] = racc; d[(q0, L('nu_beta'))] = beta
    d[(q0, L('$'))] = beta; d[(q0, L('pi'))] = dd
    d[(z0, L(('c', G + 1)))] = zs; d[(z0, L('$'))] = zd   # z0 $ conflicts with q0 $
    for c in range(G + 1): d[(zs, L(('c', c)))] = zs
    d[(zs, L('$'))] = zd
    for i, B in enumerate(Bs):
        for p in range(B['S']):
            r = S(('r', i, p)); s = S(('s', i, p))
            col[r] = {rho}; col[s] = {C(('sig', i, p))}
            d[(q0, L(('nu', i, p)))] = r
            for c in range(Sig): d[(r, L(('c', c)))] = S(('r', i, B['d'][(p, c)]))
            d[(r, L('pi'))] = s
            if p in B['fin']: d[(r, L('$'))] = racc
            else:
                bb = S(('b', i, p)); col[bb] = {rho}
                d[(q0, L(('sg', i, p)))] = bb
                d[(bb, L('t'))] = r; d[(bb, L('$'))] = beta
    k = 4 + 2 * sum(B['S'] for B in Bs)
    P = [((), (L('pi'),)), ((L('pi'),), ()), ((L('nu_acc'),), ()), ((L('nu_beta'),), ())]
    for i, B in enumerate(Bs):
        for p in range(B['S']):
            P.append(((L(('nu', i, p)),), (L('pi'),))); P.append(((L(('nu', i, p)), L('pi')), ()))
    assert len(P) == k
    return b.F(q0), k, b, P

if __name__ == '__main__':
    seed, reps, maxst, modes = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4].split(',')
    sel = sys.argv[5] if len(sys.argv) > 5 else 'any'
    maxm = int(sys.argv[6]) if len(sys.argv) > 6 else 2
    rng = random.Random(seed); G = 2; stats = {}
    for r in range(reps):
        while True:
            As = [rand_dfa(rng, rng.choice([1, 2, 3]), G, rng.choice([0.3, 0.5, 0.7])) for _ in range(rng.randint(1, maxm))]
            if sum(A['S'] for A in As) > maxst: continue
            u_, w_ = universal(As, G)
            if sel == 'hardyes' and not (u_ and not any(universal([A], G)[0] for A in As)): continue
            if sel == 'hardno' and not ((not u_) and len(w_) >= 2): continue
            break
        u, w = universal(As, G)
        F, k, b, P = build(As, G)
        assert verify(F, P) is None
        t = time.time(); res = []
        for md in modes:
            res.append((md, min_le(F, k, md, extra=hint_clauses(P))[0]))
        key = (u,) + tuple(x[1] for x in res); stats[key] = stats.get(key, 0) + 1
        print(r, [A['S'] for A in As], 'univ', u, 'w', w, 'k', k, 'n', F['n'], res, '%.1fs' % (time.time() - t), flush=True)
    print('SUMMARY', stats)
