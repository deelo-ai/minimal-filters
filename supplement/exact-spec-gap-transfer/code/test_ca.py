"""Integrality gap example: F_t(m) = all patterns with exactly t fixed coordinates.
tau* = 2^t (uniform cover / uniform packing); h = CAN(t,m) (covering array number).
usage: python3 test_ca.py t mmax"""
import sys, itertools, math
from hit import h_exact, tau_star, max_degree

def fam(t, m):
    out = []
    for S in itertools.combinations(range(m), t):
        for v in itertools.product('01', repeat=t):
            s = ['*'] * m
            for i, c in zip(S, v): s[i] = c
            out.append(''.join(s))
    return out

t, mmax = int(sys.argv[1]), int(sys.argv[2])
for m in range(t + 1, mmax + 1):
    F = fam(t, m)
    h = h_exact(F)
    ts = tau_star(F) if m <= 12 else float("nan")
    D = math.comb(m, t)  # every point lies in exactly C(m,t) patterns
    print(f't={t} m={m} |F|={len(F)} h={h} tau*={ts:.4f} h/tau*={h/2**t:.3f}  greedy bound (1+ln Delta)tau*={(1+math.log(D))*2**t:.2f}', flush=True)
