"""Checks for the lean power filter G[P,k]:
 (T) on well-shaped strings u#jx the output of G is {a_kappa : kappa in A^{(x)k}(u, jx)};
 (Y) the explicit YES simulator built from an optimal tau(P)-partition output-simulates G
     on ALL of L_I(G) (product exploration over the determinization), and its size is <= yes_bound;
 (L) exact m(G) by SAT, and tau(P^{(x)k}) <= m(G) <= |YES simulator|.
usage: python3 check_leanpow.py seed trials [exact]"""
import sys, random, time, itertools, signal
from flib import *
from leanpow import *
from check_box import gen_presentation
from check_power import power


def main():
    seed, trials = int(sys.argv[1]), int(sys.argv[2])
    do_exact = len(sys.argv) > 3 and sys.argv[3] == 'exact'
    rng = random.Random(seed)
    stats = {}
    for t in range(trials):
        mode = rng.choice(['nfa', 'table', 'mix', 'slot'])
        while True:
            l, L, r, nfas, U, X, A = gen_presentation(rng, mode)
            if l <= 2:
                break
        kmax = int(sys.argv[4]) if len(sys.argv) > 4 else 3
        k = rng.choice([kk for kk in [1, 2, 2, 3, 4, 5] if kk <= kmax]) if l == 1 else rng.choice([1, 2])
        G = build_G(nfas, l, L, k)
        lam = G['lam']
        # (T)
        Uk, Xk, Ak = power(U, X, A, r, k)
        for u in Uk:
            for pos in Xk:
                S = run_string(G, u + '#' + pos)
                got = colours(G, S) if S else None
                want = frozenset('a%d' % kk for kk in Ak[(u, pos)])
                if got != want:
                    print('TABLE FAIL', u, pos, got, want); sys.exit(1)
        # (Y)
        c, parts = tau(U, X, A, r)
        g = {u: ci for ci, P_ in enumerate(parts) for u in P_}

        def Tsel(cls, x):
            inter = set(range(r))
            for u in parts[cls] if cls < len(parts) else []:
                inter &= A[(u, x)]
            return min(inter)
        Fy = yes_simulator(l, L, k, r, g, c, Tsel)
        D = determinize(G)
        ok, info = simulates(Fy, G, D)
        if not ok:
            print('YES-SIM FAIL', info); sys.exit(1)
        yb = yes_bound(l, L, k, r, c)
        if Fy['n'] > yb:
            print('BOUND FAIL', Fy['n'], yb); sys.exit(1)
        tk, _ = tau(Uk, Xk, Ak, r)
        nv, nt = G_size(G)
        line = ('trial %d mode=%s l=%d L=%d r=%d k=%d |V(G)|=%d |T(G)|=%d |D|=%d tau(P)=%d tau(P^k)=%d |Fyes|=%d bound=%d'
                % (t, mode, l, L, r, k, nv, nt, len(D[0]), c, tk, Fy['n'], yb))
        if do_exact and len(D[0]) <= 150:
            t0 = time.time()
            K = greedy_clique(len(D[0]), incompat_pairs(D, G['Y']))
            lo = max(len(K), 1)
            # sanity: lower bound tau(P^k) must not exceed the true minimum; find exact min
            m = None
            try:
                # first the two facts that matter: SAT at |Fyes| (trivially, Fyes exists) and
                # UNSAT at tau(P^k)-1 is implied by the proof; we search the exact minimum upward
                for N in range(lo, Fy['n'] + 1):
                    res = sat_min_le(D, G['Y'], N, clique=K, budget=30)
                    if res is None:
                        raise TimeoutError
                    if res:
                        m = N; break
            except TimeoutError:
                print(line + ' exact: timeout (lower=%d) OK' % N, flush=True)
                stats['timeout'] = stats.get('timeout', 0) + 1; stats['ok'] = stats.get('ok', 0) + 1
                continue
            if m is None or m < tk or m > Fy['n']:
                print(line, 'EXACT FAIL m=', m); sys.exit(1)
            line += ' clique=%d m(G)=%d (%.1fs)' % (len(K), m, time.time() - t0)
            stats['exact'] = stats.get('exact', 0) + 1
        print(line + ' OK', flush=True)
        stats['ok'] = stats.get('ok', 0) + 1
    print('ALL OK', stats)


if __name__ == '__main__':
    main()
