import sys
from tiling_red import Inst, build_filter, expected_k
from filtertools import Filter
from check_red import fooling
from twocol import sat_fool
T=[1,2]
for name,H,Vr in [("NO",{(1,2)},{(1,2)}),("YES",{(1,2),(2,1)},{(1,2),(2,1)})]:
    I=Inst(T,H,Vr,1,1)
    F=Filter(*build_filter(I))
    rep,trans=F.det()
    K=fooling(I); KS=[F.run(s) for s in K]
    k=expected_k(I)
    print(name,"k=",k,"SAT (only fooling-set symmetry breaking):",sat_fool(F,rep,trans,k,KS),flush=True)
