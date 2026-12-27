"""Exact D(F) (number of reachable non-empty information states) of the block filter by BFS
over subsets (no string enumeration), compared with the refined bound of Lemma 3.6:
for b >= 2:  D(F) <= |T| (4n+30) 2^{2n},  i.e. log2 D <= 2n + log2|T| + log2(4n+30).
usage: python3 dcount.py SEED"""
import sys, random, math
from blockfilter import Inst, to_filter

def D_exact(inst):
    V0, delta, col = to_filter(inst.components())
    start = frozenset(V0)
    seen = {start}; stack = [start]
    while stack:
        X = stack.pop()
        succ = {}
        for v in X:
            for y, ws in delta[v].items():
                succ.setdefault(y, set()).update(ws)
        for y, W in succ.items():
            W = frozenset(W)
            if W not in seen:
                seen.add(W); stack.append(W)
    return len(seen)

if __name__ == '__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    for (b, beta, nt) in [(2,1,2),(2,1,4),(3,1,2),(3,1,5),(4,1,2),(2,2,2),(2,2,3),(3,2,2),(2,3,2),(5,1,3)]:
        T = list(range(nt))
        Rh = {(a, c) for a in T for c in T if random.random() < 0.6}
        Rv = {(a, c) for a in T for c in T if random.random() < 0.6}
        inst = Inst(b, beta, T, 0, Rh, Rv)
        n = b * beta
        D = D_exact(inst)
        bound = nt * (4 * n + 30) * 2 ** (2 * n)
        k0 = inst.k0()
        print(f"b={b} beta={beta} n={n} |T|={nt}: D={D}  2^(2n)={2**(2*n)}  k0={k0}  "
              f"log2D-2n={math.log2(D)-2*n:.3f}  bound={bound}  ok={k0 <= D <= bound}", flush=True)
        assert k0 <= D <= bound
    print("all within bounds")
