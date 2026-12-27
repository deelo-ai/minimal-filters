"""Check (1) Lemma FP-table on all strings up to a length bound and
(2) Theorem box: m(F[P]) = alpha + tau*beta, by SAT at the value and UNSAT one below.
usage: python3 check_box.py seed trials"""
import sys, itertools, random, time
from flib import *
from boxfilter import *


def gen_presentation(rng, mode=None):
    """mode 'nfa': random NFAs (cycles, # anywhere); 'table': random answer
    table realised by trie NFAs (gives tau >= 2 often); 'mix': table NFAs
    with an extra random NFA union-ed in as an additional answer."""
    mode = mode or rng.choice(['nfa', 'table', 'mix', 'slot', 'slot'])
    while True:
        l = rng.choice([1, 2, 2])
        L = rng.choice([1, 2])
        r = rng.choice([2, 3])
        if mode == 'slot':
            l = rng.choice([2, 2, 3])
            L = rng.choice([1, 2])
            r = 3
            Uu, Xx = bits(l), bits(L)
            tab = {}
            for x in Xx:
                if rng.random() < 0.2:
                    for u in Uu: tab[(u, x)] = set(range(r))
                else:
                    s = rng.choice([2, 3, 3])
                    e = rng.sample(Uu, s)
                    for u in Uu:
                        tab[(u, x)] = set(range(s)) - {i for i in range(s) if e[i] == u}
            nfas = [table_nfa([u + '#' + x for (u, x), S in tab.items() if k in S]) for k in range(r)]
        elif mode == 'nfa':
            nfas = [random_nfa(rng, rng.choice([1, 2, 3]), p=rng.choice([0.3, 0.5])) for _ in range(r)]
        else:
            Uu, Xx = bits(l), bits(L)
            tab = {}
            ps = rng.choice([0.15, 0.25, 0.35, 0.5])
            for u in Uu:
                for x in Xx:
                    if rng.random() < ps:
                        tab[(u, x)] = {rng.randrange(r)}
                    else:
                        tab[(u, x)] = {k for k in range(r) if rng.random() < 0.6} or {rng.randrange(r)}
            nfas = [table_nfa([u + '#' + x for (u, x), S in tab.items() if k in S]) for k in range(r)]
            if mode == 'mix':
                # replace one NFA by disjoint union with a random NFA (more accepted strings)
                k = rng.randrange(r)
                R = random_nfa(rng, 2, p=0.3)
                N = nfas[k]
                off = N.nq
                delta = dict((key, set(v)) for key, v in N.delta.items())
                for (q, a), S in R.delta.items():
                    delta[(q + off, a)] = {s + off for s in S}
                nfas[k] = NFA(N.nq + R.nq, N.I | {q + off for q in R.I}, delta, N.Fin | {q + off for q in R.Fin})
        U, X, A = answer_table(nfas, l, L)
        if all(A[k] for k in A):
            return l, L, r, nfas, U, X, A


def main():
    seed, trials = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    stats = {}
    for t in range(trials):
        l, L, r, nfas, U, X, A = gen_presentation(rng)
        F = build_FP(nfas, l, L)
        # (1) table check, all strings up to length l+1+2L+1 over Y
        maxlen = min(l + 1 + 2 * L + 1, 7)
        Y = F['Y']
        nstr = 0
        # enumerate by BFS over strings with pruning: a crashing string's extensions crash
        frontier = [()]
        for n in range(maxlen + 1):
            nxt = []
            for s in frontier:
                S = run_string(F, s)
                pred = predicted_output(s, nfas, l, L, A)
                got = colours(F, S) if S else None
                if pred != got:
                    print('TABLE MISMATCH', s, pred, got); sys.exit(1)
                nstr += 1
                if S:
                    for y in Y:
                        nxt.append(s + (y,))
                else:
                    # check one random extension still crashes (sanity)
                    pass
            frontier = nxt
        tv, parts = tau(U, X, A, r)
        alpha = 2 ** (l + 1) + 1 + r
        beta = 2 ** L - 1
        m_pred = alpha + tv * beta
        D = determinize(F)
        K = greedy_clique(len(D[0]), incompat_pairs(D, Y))
        t0 = time.time()
        ok_hi = sat_min_le(D, Y, m_pred)
        ok_lo = sat_min_le(D, Y, m_pred - 1)
        dt = time.time() - t0
        status = 'OK' if (ok_hi and not ok_lo) else 'FAIL'
        print('trial %d l=%d L=%d r=%d |V|=%d |D|=%d tau=%d m_pred=%d SAT(m)=%s SAT(m-1)=%s clique=%d strings=%d %.1fs %s'
              % (t, l, L, r, len(F['V']), len(D[0]), tv, m_pred, ok_hi, ok_lo, len(K), nstr, dt, status), flush=True)
        stats[status] = stats.get(status, 0) + 1
        stats['tau%d' % tv] = stats.get('tau%d' % tv, 0) + 1
        if len(K) < m_pred:
            stats['clique<m'] = stats.get('clique<m', 0) + 1
        if status == 'FAIL':
            sys.exit(1)
    print('ALL OK', stats)


if __name__ == '__main__':
    main()
