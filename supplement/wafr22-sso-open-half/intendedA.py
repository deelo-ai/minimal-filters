"""Explicit YES-simulator of Theorem A (size k) checked by the exact BFS checker (no SAT).
Also checks that it violates strict SSO (expected), and records where."""
import sys, random
from dfa import rand_dfa, universal
import redA
from ssosolve import check, checkL, post
from collections import deque

def intended(As, G):
    F, k, b, P = redA.build(As, G)
    st, L = b.st, b.let
    Bs = [redA.prep(A, G) for A in As]
    V = {}
    def v(name):
        if name not in V: V[name] = len(V)
        return V[name]
    I = v('I'); D = v('D'); A = v('Acc'); B = v('B')
    E = {}
    def e(u, a, w): E.setdefault((u, L[a]), set()).add(w)
    col = {}
    col[I] = b.cols['rho']; col[D] = b.cols['bot']; col[A] = b.cols['acc']; col[B] = b.cols['gam']
    e(I, '$', B); e(I, 'pi', D); e(I, 'nu_acc', A); e(I, 'nu_beta', B)
    for i, Bi in enumerate(Bs):
        for p in range(Bi['S']):
            T = v(('T', i, p)); S = v(('S', i, p)); col[T] = b.cols['rho']; col[S] = b.cols[('sig', i, p)]
    for i, Bi in enumerate(Bs):
        e(I, '#', V[('T', i, Bi['init'])])
        for p in range(Bi['S']):
            T = V[('T', i, p)]
            e(I, ('nu', i, p), T); e(T, 'pi', V[('S', i, p)])
            for c in range(G + 2): e(T, ('c', c), V[('T', i, Bi['d'][(p, c)])])
            if p in Bi['fin']: e(T, '$', A)
            else:
                e(I, ('sg', i, p), I); e(I, ('sg', i, p), T); e(T, 't', T)
    Gs = dict(k=len(V), col=[col[u] for u in range(len(V))], init=[I], E=E)
    return F, k, Gs

if __name__ == '__main__':
    seed, reps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed); G = 2; stats = {}
    for r in range(reps):
        As = [rand_dfa(rng, rng.choice([1, 2, 3, 4]), G, rng.choice([0.3, 0.5, 0.7])) for _ in range(rng.randint(1, 4))]
        u, w = universal(As, G)
        F, k, Gs = intended(As, G)
        assert Gs['k'] == k
        try:
            ok, dead = check(F, Gs, sso=False)
        except AssertionError as ex:
            ok, dead = 'COMPAT-FAIL', str(ex)
        bad = checkL(F, Gs) if ok is True else None
        strict = None
        if ok is True and not bad:
            try:
                check(F, Gs, sso=True); strict = True
            except AssertionError: strict = False
        key = (u, ok if ok is not True else True, bool(bad), strict); stats[key] = stats.get(key, 0) + 1
    print(stats)
