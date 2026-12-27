"""Check [O2] Lemma 7.4 (b)-(d) on abstract answer tables (they depend only on the table):
 (b) S subset U^k shareable  iff  every projection pi_j(S) shareable in P (exhaustive over all S)
 (c) tau(P) <= tau(P^k) <= tau(P)^k
 (d) tau(P^k) >= tau_f(P^k) >= tau_f(P)^k   (and we also report tau_f(P^k) vs tau_f(P)^k)
usage: python3 check_power.py seed trials"""
import sys, random, itertools
from flib import shareable, tau, tau_f, bits


def rand_table(rng, l, L, r):
    U, X = bits(l), bits(L)
    A = {}
    mode = rng.choice(['dense', 'slot'])
    for x in X:
        if mode == 'slot' and rng.random() < 0.8:
            s = rng.choice([2, 2, 3]) if len(U) >= 3 else 2
            s = min(s, r)
            e = rng.sample(U, s)
            for u in U:
                A[(u, x)] = frozenset(set(range(s)) - {i for i in range(s) if e[i] == u})
        else:
            for u in U:
                A[(u, x)] = frozenset({k for k in range(r) if rng.random() < 0.5} or {rng.randrange(r)})
    return U, X, A


def power(U, X, A, r, k):
    lam = max(0, (k - 1).bit_length())
    Uk = [''.join(t) for t in itertools.product(U, repeat=k)]
    Xk = []
    Ak = {}
    l = len(U[0])
    for jb in bits(lam) if lam > 0 else ['']:
        j = int(jb, 2) if jb else 0
        for x in X:
            pos = jb + x
            Xk.append(pos)
            for u in Uk:
                if j < k:
                    Ak[(u, pos)] = A[(u[j * l:(j + 1) * l], x)]
                else:
                    Ak[(u, pos)] = frozenset(range(r))
    return Uk, Xk, Ak


def main():
    seed, trials = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    stats = dict(trials=0, subsets=0, strict_c_upper=0, strict_d=0)
    for t in range(trials):
        l = rng.choice([1, 2])
        k = rng.choice([2, 3]) if l == 1 else 2
        L = rng.choice([1, 2])
        r = 3
        U, X, A = rand_table(rng, l, L, r)
        Uk, Xk, Ak = power(U, X, A, r, k)
        # (b) exhaustive
        n = len(Uk)
        for mask in range(1, 2 ** n):
            S = [Uk[i] for i in range(n) if mask >> i & 1]
            lhs = shareable(S, Xk, Ak, r)
            rhs = all(shareable({u[j * l:(j + 1) * l] for u in S}, X, A, r) for j in range(k))
            if lhs != rhs:
                print('FAIL (b)', S); sys.exit(1)
            stats['subsets'] += 1
        t1, _ = tau(U, X, A, r)
        tk, _ = tau(Uk, Xk, Ak, r)
        f1 = tau_f(U, X, A, r)
        fk = tau_f(Uk, Xk, Ak, r)
        ok = (t1 <= tk <= t1 ** k) and (tk >= fk - 1e-9) and (fk >= f1 ** k - 1e-7)
        if tk < t1 ** k: stats['strict_c_upper'] += 1
        if abs(fk - f1 ** k) > 1e-7: stats['strict_d'] += 1
        print('trial %d l=%d k=%d L=%d tau=%d tau_k=%d tau^k=%d tau_f=%.4f tau_f^k=%.4f tau_f(P^k)=%.4f %s'
              % (t, l, k, L, t1, tk, t1 ** k, f1, f1 ** k, fk, 'OK' if ok else 'FAIL'), flush=True)
        if not ok:
            sys.exit(1)
        stats['trials'] += 1
    print('ALL OK', stats)


if __name__ == '__main__':
    main()
