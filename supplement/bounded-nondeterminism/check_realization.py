"""Check L_I(F) = L and C(F,s) = S(s) exactly (Lemma 3.3), and measure the parameters
(components, width, ambiguity, depth, D) for random tile sets."""
import sys, random
from blockfilter import *

def params(inst):
    comps = inst.components()
    V0, delta, col = to_filter(comps)
    L = explore(V0, delta, col)
    Sp = inst.spec()
    assert set(L) == set(Sp), (len(L), len(Sp), list(set(L) ^ set(Sp))[:5])
    for s, X in L.items():
        assert output(X, col) == Sp[s], (s, output(X, col), Sp[s])
    # ambiguity of a union of DFAs = number of components alive = |V_F(s)| here
    width = max(len(X) for X in L.values())
    D = len(set(L.values()))
    depth = max(len(s) for s in L)
    nV = len(col); nY = len(inst.Y()); ntau = sum(len(dv) for dv in delta.values())
    return dict(comps=len(comps), width=width, D=D, depth=depth, V=nV, Y=nY, tau=ntau,
                k0=inst.k0(), L=len(L))

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
for (b, beta, nt) in [(1, 1, 2), (1, 1, 3), (2, 1, 2), (1, 2, 2), (3, 1, 2), (2, 2, 1)]:
    for trial in range(2):
        T = list(range(nt))
        Rh = {(a, c) for a in T for c in T if random.random() < 0.6}
        Rv = {(a, c) for a in T for c in T if random.random() < 0.6}
        inst = Inst(b, beta, T, 0, Rh, Rv)
        p = params(inst)
        print(f"b={b} beta={beta} |T|={nt}: OK realization;", p,
              " 6beta+6 =", 6 * beta + 6, " 4beta+5 =", 4 * beta + 5)
