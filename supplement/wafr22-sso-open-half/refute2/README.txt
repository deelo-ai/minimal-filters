refute2 (independent refuter #2, track sso-r1).  Run all from this directory.
python3 vac.py 1 200000        -> sso_L is implied by R1 when spec colours are singletons (no (True,False) cell)
python3 runE2.py par2 n rest   -> exact strict-SSO min of F_rest (y-free tracker family, unary par2): 17
python3 runE2.py par2 n full   -> exact min of F (with z-branch): 18   [par2 = {even},{odd}: universal, neither alone]
python3 runE2.py par2no n rest/full -> 16 / 17 (C2 consistent);  u1n1 n rest/full -> 15 / 15
python3 valsym.py {u1|n1} n {rest|full} -> symmetry hint agrees with unhinted solver (AGREE)
python3 dump.py par2 n rest 17 -> optimal F_rest simulator: cross-DFA paired tracks {r_{1,0},r_{2,1}}, {r_{1,1},r_{2,0}}, {r_{1,dd},r_{2,dd}}
python3 paired2.py             -> explicit hand-built simulators: y-free rest 17 / full 18; y-variant rest 22 / full 23 (all valid)
python3 intendedC.py           -> the 'two absorbers X_r, X_y' design of FINAL s4.3 is not a simulator (nu_{r,1,0} a $ dies)
python3 onek.py par2 y {rest|full} K -> single hinted budget query for the y-variant (see K_*.txt)
