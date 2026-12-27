"""Independent filter-level check of the exact identity m(F[P]) = alpha + tau*beta
(open2 Thm 3.3), alpha = 2^(ell+1)+1+r, beta = 2^L - 1, using my own construction of F[P]
and my own SAT encoding of 'exists a K-state deterministic output-simulator'.
mode 'rand': random total box presentations.  mode 'pow': cheap powers (Lemma 5.1) of
random small presentations, k=2, padding t in {0,1}."""
import sys, random, time
from boxlib import *
mode = sys.argv[1]; seed = int(sys.argv[2]); trials = int(sys.argv[3])
rng = random.Random(seed); n_ok = 0; taus = {}
for tr in range(trials):
    if mode == 'rand':
        ell = 1 if rng.random() < 0.5 else 2; L = rng.randint(1, 2); r = rng.randint(2, 3)
        box = make_total(Box(ell, L, [random_nfa(rng.randint(1, 3), rng, pdens=0.45) for _ in range(r)]), rng)
    else:
        ell, L, r = 1, 1, rng.randint(2, 3)
        base = make_total(Box(ell, L, [random_nfa(rng.randint(1, 3), rng, pdens=0.45) for _ in range(r)]), rng)
        box = cheap_power(base, 2, rng.randint(0, 1))
        # sanity: the power has the intended table
        assert box.table() == intended_power_table(base, 2, box.L - 1 - 1)
    T = box.table(); assert all(T.values())
    tau = tau_brute(box.ell, box.L, T, box.r)
    alpha = 2 ** (box.ell + 1) + 1 + box.r; beta = 2 ** box.L - 1; pred = alpha + tau * beta
    t0 = time.time()
    sat, unsat_below, nD, ncl = min_filter_check(box, pred)
    taus[tau] = taus.get(tau, 0) + 1
    print(f'trial {tr}: ell={box.ell} L={box.L} r={box.r} tau={tau} predicted m={pred} '
          f'SAT@m={sat} UNSAT@m-1={unsat_below} |Det|={nD} clique={ncl} ({time.time()-t0:.1f}s)', flush=True)
    if not (sat and unsat_below):
        print('FAIL'); sys.exit(1)
    n_ok += 1
print('ALL OK', n_ok, 'tau histogram', taus)
