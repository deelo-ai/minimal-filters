"""(1) Exact minima of G[P,k] for a 2-colourable P (YES-type) and a P with tau_f=3 (NO-type)
(2) size of G[P,k] versus k, compared with the size of F[P^{[k,t]}] (supplement/union-inapprox-base route) computed
from [O2, Lemma 3.6] and supplement/union-inapprox-base Lemma 5.1(b).
usage: python3 gap_scaling.py exact KMAX | python3 gap_scaling.py size"""
import sys, time
from flib import *
from leanpow import *
from check_power import power


def slot_pres(l, edges, L):
    """slot presentation: position x (L bits) carries edges[x] (or void if x >= len(edges))."""
    U, X = bits(l), bits(L)
    r = max(len(e) for e in edges)
    tab = {}
    for xi, x in enumerate(X):
        for u in U:
            if xi < len(edges):
                e = edges[xi]
                tab[(u, x)] = set(range(len(e))) - {i for i in range(len(e)) if e[i] == u}
            else:
                tab[(u, x)] = set(range(r))
    nfas = [table_nfa([u + '#' + x for (u, x), S in tab.items() if k in S]) for k in range(r)]
    U, X, A = answer_table(nfas, l, L)
    return nfas, U, X, A, r


def exact(kmax):
    yes = slot_pres(1, [('0', '1')], 1)                       # one edge: tau = tau_f = 2
    no = slot_pres(2, [('00', '01'), ('01', '10'), ('00', '10')], 2)  # triangle + isolated: tau = tau_f = 3
    for name, (nfas, U, X, A, r), l, L in [('YES', yes, 1, 1), ('NO', no, 2, 2)]:
        c, parts = tau(U, X, A, r)
        g = {u: ci for ci, P_ in enumerate(parts) for u in P_}

        def Tsel(cls, x):
            inter = set(range(r))
            for u in parts[cls]:
                inter &= A[(u, x)]
            return min(inter)
        print('%s: tau(P)=%d tau_f(P)=%.3f' % (name, c, tau_f(U, X, A, r)), flush=True)
        for k in range(1, kmax + 1):
            if name == 'NO' and k > 2:
                break
            G = build_G(nfas, l, L, k)
            D = determinize(G)
            Fy = yes_simulator(l, L, k, r, g, c, Tsel)
            assert simulates(Fy, G, D)[0]
            Uk, Xk, Ak = power(U, X, A, r, k)
            tk = tau(Uk, Xk, Ak, r)[0] if len(Uk) <= 16 else None
            K = greedy_clique(len(D[0]), incompat_pairs(D, G['Y']))
            t0 = time.time()
            m = None
            note = ''
            for N in range(len(K), Fy['n'] + 1):
                res = sat_min_le(D, G['Y'], N, clique=K, budget=120)
                if res is None:
                    note = 'timeout at N=%d (so m>=%d)' % (N, N); break
                if res:
                    m = N; break
            nv, nt = G_size(G)
            print('  k=%d |V(G)|=%d |T(G)|=%d |D|=%d clique=%d tau(P^k)=%s m(G)=%s |Fyes|=%d %s (%.1fs)'
                  % (k, nv, nt, len(D[0]), len(K), tk, m, Fy['n'], note, time.time() - t0), flush=True)


def sizes():
    # a fixed source presentation with l=L=p, |Q|=p states, |Delta|=p transitions per NFA, r=4
    for p in [8, 16]:
        r, Q, Dl = 4, p, 2 * p
        l = L = p
        print('p=%d (l=L=|Q|=p, |Delta|=2p, r=4)' % p)
        for k in [2, 4, 8, 16, 32, 64, 128, 256]:
            lam = (k - 1).bit_length()
            # G[P,k]: per kappa
            q_states = (k - 1) * l + 1 + k * l * Q + (k - 1) * Q + k * lam * Q + L * Q
            void = (1 + 2 * lam + L) if k < 2 ** lam else 0
            VG = r * q_states + r + void
            TG = r * (2 * (k - 1) * l + k * (l + 1) * Dl + 2 * (k - 1) * Q * 2 + k * lam * Q + L * Dl)
            # F[P^{[k,t]}] (supplement/union-inapprox-base): Q' from Lemma 5.1(b), vertices from [O2, Lemma 3.6]
            t = k * l + (r - 1).bit_length() + 2
            Qp = (k - 1) * l + 1 + k * l * Q + (k - 1) * Q + k * lam * Q + (L + 1) * Q + t + lam + 2
            lp, Lp = k * l, lam + L + t
            VF = (lp + 1) + lp * (lp + 1) + Lp + Lp * (Lp - 1) + 2 + r + (lp + 1 + 2 * Lp) * r * Qp
            # guaranteed log2-gap: G: log2(B/A) with B=8^k, A=yes_bound(c=2); approx: 2k-1
            A = yes_bound(l, L, k, r, 2)
            import math
            gapG = 3 * k - math.log2(A)
            print('  k=%4d |V(G)|=%9d |T(G)|~%9d  log2gap(G)=%8.1f  gap/|V(G)|=%.4f || |V(F[Q])|=%12d  gap(F)=%d  gap/sqrt|V(F)|=%.4f'
                  % (k, VG, TG, gapG, gapG / VG, VF, 2 * k - 1, (2 * k - 1) / VF ** 0.5))


if __name__ == '__main__':
    if sys.argv[1] == 'exact':
        exact(int(sys.argv[2]))
    else:
        sizes()
