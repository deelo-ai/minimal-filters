"""Y_n for larger n without SAT: (i) the explicit (n+1)-state DFA separates; (ii) the explicit 3-class
cover G1 = {init,(k,b),ACC}, G2 = {(k,0)',REJ}, G3 = {(k,1)'} is Bad-independent and covers every cell.
usage: python3 compactfam_big.py N1 N2"""
import sys, time
from compactfam import build, explicit_dfa_ok
for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    t = time.time()
    inst, st, let = build(n); B = inst.bad(); C = inst.cells()
    G1 = {v for x, v in st.items() if x == 'init' or x == 'ACC' or (isinstance(x, tuple) and len(x) == 2)}
    G2 = {v for x, v in st.items() if x == 'REJ' or (isinstance(x, tuple) and x[0] == 'P' and x[2] == 0)}
    G3 = {v for x, v in st.items() if isinstance(x, tuple) and x[0] == 'P' and x[2] == 1}
    indep = all((u, v) not in B for G in (G1, G2, G3) for u in G for v in G)
    cover = all(any(c <= G for G in (G1, G2, G3)) for c in C)
    print(f"n={n} |V|={inst.n} cells={len(C)} 3-cover-independent={indep} covers-all-cells={cover} "
          f"explicit_{n+1}_DFA_separates={explicit_dfa_ok(inst, let, n)} t={time.time()-t:.1f}s", flush=True)
