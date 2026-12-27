"""Compact index family Y_n: |V| = 4n+3 (linear, not Theta(n^2)). Letters z_{k,b} ('bit k is b').
init loops on every z and on z_{k,b} also moves to (k,b); (k,b) loops on z_{k2,.} for k2 != k (so no cell holds both (k,0),(k,1)).
(k,b) -#-> ACC ; (k,b) -y_k-> (k,b)' ; (k,b)' -#-> REJ ;
sigma_{k1,b1,k2,1-b1}: (k1,b1)' -> ACC, (k2,1-b1)' -> REJ  (k1 != k2)."""
import sys, time
sys.path.insert(0, '.')
from sep import *
def build(n):
    ids = {}; lets = {}
    S = lambda x: ids.setdefault(x, len(ids)); L = lambda x: lets.setdefault(x, len(lets))
    tr = {}
    def add(u, a, v): tr.setdefault((S(u), L(a)), set()).add(S(v))
    S('init')
    for k in range(n):
        for b in (0, 1):
            add('init', ('z', k, b), 'init'); add('init', ('z', k, b), (k, b))
            for k2 in range(n):
                for b2 in (0, 1):
                    if k2 != k: add((k, b), ("z", k2, b2), (k, b))
            add((k, b), '#', 'ACC'); add((k, b), ('y', k), ('P', k, b)); add(('P', k, b), '#', 'REJ')
    for k1 in range(n):
        for k2 in range(n):
            if k1 != k2:
                for b1 in (0, 1):
                    a = ('s', k1, b1, k2, 1-b1)
                    add(('P', k1, b1), a, 'ACC'); add(('P', k2, 1-b1), a, 'REJ')
    return NFA(len(ids), len(lets), tr, {S('init')}, {S('ACC')}, {S('REJ')})
if __name__ == '__main__':
  for n in range(2, int(sys.argv[1])+1):
    A = build(n); t = time.time()
    assert A.disjoint()
    C = A.cells(); B = A.bad()
    k = chromatic(C, B)
    print(f"n={n} |V|={A.n} |Sigma|={A.sig} cells={len(C)} kappa={k} sep_n={minsep_sat(A, n)} sep_n+1={minsep_sat(A, n+1)} t={time.time()-t:.1f}", flush=True)
