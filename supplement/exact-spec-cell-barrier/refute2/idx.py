"""Independent build of the index family X_n; check disjointness, kappa, minsep."""
import sys, time
sys.path.insert(0, '.')
from sep import *
def build(n):
    ids = {}; lets = {}
    S = lambda x: ids.setdefault(x, len(ids)); L = lambda x: lets.setdefault(x, len(lets))
    tr = {}
    def add(u, a, v): tr.setdefault((S(u), L(a)), set()).add(S(v))
    init = S('init')
    # guess k at start; state (k, p, b): p bits read, b recorded bit or None
    for k in range(n):
        for p in range(n):
            for b in ([None] if p <= k else [0, 1]):
                src = 'init' if p == 0 else (k, p, b)
                for bit in (0, 1):
                    add(src, bit, (k, p+1, bit if p == k else b))
    for k in range(n):
        for b in (0, 1):
            add((k, n, b), '#', 'ACC'); add((k, n, b), ('y', k), ('P', k, b)); add(('P', k, b), '#', 'REJ')
    for k1 in range(n):
        for k2 in range(n):
            if k1 != k2:
                for b1 in (0, 1):
                    a = ('s', k1, b1, k2, 1-b1)
                    add(('P', k1, b1), a, 'ACC'); add(('P', k2, 1-b1), a, 'REJ')
    return NFA(len(ids), len(lets), tr, {init}, {S('ACC')}, {S('REJ')})
for n in range(2, int(sys.argv[1])+1):
    A = build(n); t = time.time()
    assert A.disjoint()
    C = A.cells(); B = A.bad()
    k = chromatic(C, B)
    lo = minsep_sat(A, n)  # expect False
    hi = minsep_sat(A, n+1)
    print(f"n={n} |V|={A.n} cells={len(C)} kappa={k} sep_with_n_states={lo} sep_with_n+1={hi} t={time.time()-t:.1f}", flush=True)
