"""Design TRK(y): strict SSO.  F_rest = trackers r_{i,p} (nonfinal $ dirty: gamma) and y_{i,p} (nonfinal $ -> accY),
both colour rho, with omega-trick start o_i.  F = F_rest + (# -> z0 -omega-> z*, z* -c-> z*, z* -$-> acc).
Theorem C: min(F) in {min(F_rest), min(F_rest)+1}, and = +1 if not union-universal (proved).
Question tested: YES => min(F) = min(F_rest) ?"""
import sys, random, time
from dfa import rand_dfa, universal
from red_cells import Bld
from ssosolve import min_le

def prep(A, G):
    n = A['S']; o = n; dd = n + 1; om = G
    d = dict(A['d'])
    for a in range(G):
        d[(o, a)] = dd; d[(dd, a)] = dd
    d[(o, om)] = A['init']
    for p in range(n): d[(p, om)] = dd
    d[(dd, om)] = dd
    return dict(S=n + 2, d=d, fin=set(A['fin']) | {o}, init=o)

def build(As, G, withz, withy=True):
    Bs = [prep(A, G) for A in As]; Sig = G + 1
    b = Bld(); S, L, C, d, col = b.S, b.L, b.C, b.d, b.col
    rho = C('rho')
    q0 = S('q0'); col[q0] = {C('rho0')}
    racc = S('racc'); beta = S('beta'); ydol = S('y$')
    col[racc] = {C('acc')}; col[beta] = {C('gam')}; col[ydol] = {C('accY')}
    d[(q0, L('nu_acc'))] = racc; d[(q0, L('nu_beta'))] = beta; d[(q0, L('nu_y$'))] = ydol
    for i, B in enumerate(Bs):
        for p in range(B['S']):
            s = S(('s', i, p)); col[s] = {C(('sig', i, p))}
            kinds = ('r', 'y') if withy else ('r',)
            for kind in kinds:
                x = S((kind, i, p)); col[x] = {rho}
                d[(q0, L(('nu', kind, i, p)))] = x
                for c in range(Sig): d[(x, L(('c', c)))] = S((kind, i, B['d'][(p, c)]))
                d[(x, L(('pi', i)))] = s
                if p in B['fin']: d[(x, L('$'))] = racc
                else: d[(x, L('$'))] = beta if kind == 'r' else ydol
    if withz:
        z0 = S('z0'); zs = S('z*'); col[z0] = {rho}; col[zs] = {rho}
        d[(q0, L('#'))] = z0; d[(z0, L(('c', G)))] = zs
        for c in range(G): d[(zs, L(('c', c)))] = zs
        d[(zs, L('$'))] = racc
    return b.F(q0), b

def minimum(F, lo, hi, mode='sso'):
    for k in range(lo, hi + 1):
        if min_le(F, k, mode)[0]: return k
    return None

if __name__ == '__main__':
    seed, reps, maxst, withy = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] == 'y'
    sel = sys.argv[5] if len(sys.argv) > 5 else 'any'
    rng = random.Random(seed); G = 2
    for r in range(reps):
        while True:
            As = [rand_dfa(rng, rng.choice([1, 2]), G, rng.choice([0.3, 0.5, 0.7])) for _ in range(rng.choice([1, 2]))]
            if sum(A['S'] for A in As) > maxst: continue
            u_, w_ = universal(As, G)
            if sel == 'hardyes' and not (u_ and not any(universal([A], G)[0] for A in As)): continue
            break
        u, w = universal(As, G)
        Fr, _ = build(As, G, False, withy); F, _ = build(As, G, True, withy)
        t = time.time()
        lo = 4 + sum(A['S'] + 2 for A in As)   # rigid colours (rho0, acc, gam, accY, sigmas) as a safe lower bound
        if not withy: lo -= 1
        mr = minimum(Fr, lo, 80); mz = minimum(F, mr, 80)
        print(r, [A['S'] for A in As], 'univ', u, 'w', w, 'rest', mr, 'full', mz, 'diff', mz - mr, '%.1fs' % (time.time() - t), flush=True)
