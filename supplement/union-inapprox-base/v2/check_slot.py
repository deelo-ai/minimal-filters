"""Filter-level check of Theorem 3.3 on slot presentations of hypergraphs where tau = chi
exceeds the pair-conflict clique bound (so Claim 2, not the fooling-set bound, is tested).
Slot presentation built from scratch with trie NFAs; tau computed by brute force; m by SAT."""
import sys, itertools, time
from boxlib import *
def slot_box(nv_bits, edges, r, L):
    U = bits(0, nv_bits); X = bits(0, L)
    words = {k: [] for k in range(1, r + 1)}
    for xi, x in enumerate(X):
        e = edges[xi] if xi < len(edges) else None
        for ui, u in enumerate(U):
            A = set(range(1, r + 1)) if e is None else set(range(1, len(e) + 1)) - {i + 1 for i, v in enumerate(e) if v == ui}
            for k in A: words[k].append(tuple(u) + ('#',) + tuple(x))
    return Box(nv_bits, L, [trie_nfa(words[k], k) for k in range(1, r + 1)])
def chi(nv, edges):
    for c in range(1, nv + 1):
        for col in itertools.product(range(c), repeat=nv):
            if all(len({col[v] for v in e}) > 1 for e in edges): return c
if __name__ == "__main__":
    cases = {
     'K4^(3)': (2, [(0,1,2),(0,1,3),(0,2,3),(1,2,3)], 3, 2),
     'star+triple': (2, [(0,1),(0,2),(1,2,3)], 3, 2),
     'K3 + pendant': (2, [(0,1),(1,2),(0,2),(2,3)], 2, 2),
    }
    for name, (lb, edges, r, L) in cases.items():
        box = slot_box(lb, edges, r, L); T = box.table(); assert all(T.values())
        tau = tau_brute(lb, L, T, r); c = chi(2 ** lb, edges)
        alpha = 2 ** (lb + 1) + 1 + r; beta = 2 ** L - 1; pred = alpha + tau * beta
        t0 = time.time(); sat, unsat, nD, ncl = min_filter_check(box, pred)
        print(f'{name}: chi={c} tau={tau} predicted m={pred} SAT@m={sat} UNSAT@m-1={unsat} |Det|={nD} clique={ncl} ({time.time()-t0:.1f}s)', flush=True)
        assert tau == c and sat and unsat
    print('ALL OK')

