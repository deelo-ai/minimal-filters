"""Curated 'globally constrained' tile systems on the 4x4 grid (n = b*beta = 2)."""
import sys, time
from blockfilter import *
from minsat import *
from tiling import tilings, yes_simulator
from test_min import fooling_check, fixed_pairs
b, beta = int(sys.argv[1]), int(sys.argv[2])
cases = {
 'chain3 (NO: rows need 4 distinct tiles)': ([0,1,2], {(0,1),(1,2)}, {(a,a) for a in range(3)}),
 'chain4 (YES)': ([0,1,2,3], {(0,1),(1,2),(2,3)}, {(a,a) for a in range(4)}),
 'checkerboard (YES)': ([0,1], {(0,1),(1,0)}, {(0,1),(1,0)}),
 'alternating rows, constant columns (YES)': ([0,1], {(0,1),(1,0)}, {(0,0),(1,1),(0,1)}),
 'diag3 (NO: columns need 4 distinct)': ([0,1,2], {(a,a) for a in range(3)}, {(0,1),(1,2)}),
 'shift4 (YES)': ([0,1,2,3], {(a,(a+1)%4) for a in range(4)}, {(a,(a+1)%4) for a in range(4)}),
 'Rh/Rv interplay (NO)': ([0,1], {(0,1),(1,1)}, {(0,0),(1,0)}),
 'monotone (YES)': ([0,1,2], {(0,0),(0,1),(1,1)}, {(0,0),(1,2),(0,2)}),
}
for name, (T, Rh, Rv) in cases.items():
    inst = Inst(b, beta, T, 0, Rh, Rv)
    V0, delta, col = to_filter(inst.components())
    L = explore(V0, delta, col)
    co = lambda X: output(X, col)
    ids, edges, colours, sid = det_graph(L, co)
    t1 = time.time()
    R = fooling_check(inst, L, co)
    til = tilings(beta * b, T, 0, Rh, Rv)
    res = simulate_sat(len(ids), sid[()], edges, colours, sorted(ALL), inst.Y(), inst.k0(), fixed=fixed_pairs(inst, R))
    assert (res is not None) == bool(til)
    if res is not None:
        assert check_simulator(L, co, res[0], res[1])[0]
        dl, cl, q0, nq = yes_simulator(inst, til[0]); assert check_simulator(L, co, dl, cl, q0)[0]
    print(f"b={b} beta={beta} {name}: tiling={bool(til)} min<=k0={res is not None} (k0={inst.k0()}, D={len(ids)}) {time.time()-t1:.1f}s", flush=True)
print("all curated cases agree")
