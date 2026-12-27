import sys
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
from moore import moore_min
from pcount import Pmax
for fam,m,n in [(['0','1'],1,5),(['0'],1,5),(['0*','1*'],2,6),(['00','01','10','11'],2,6)]:
    M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
    W2=add_parity_queries(undirected(W))
    Dt,Do,q0,St=build_D(W,S)
    Dt2,Do2,q02,St2=parity_product_par(Dt,Do,q0,St,W2)
    T=2**(n+1)-1; pm=Pmax(m,len(W['eps']),n)
    mm=moore_min(Dt2,Do2,W2['letters'])
    print(fam,'n',n,'hT',h*T,'Pmax',pm,'|D_und|',len(St2),'P_und',len(St2)-h*T,'moore',mm,'moore-hT',mm-h*T, 'exceeds', mm-h*T>pm)
    if len(sys.argv)>1: print(check_simulator(Dt2,Do2,q02,W2['V0'],W2['delta'],W2['letters'],W2['col'])[:2])
