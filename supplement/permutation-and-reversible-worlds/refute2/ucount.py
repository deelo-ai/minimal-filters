import sys
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
def run(fam,m,n,check):
    M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
    Dt,Do,q0,St=build_D(W,S)
    W2=add_parity_queries(undirected(W))
    Dt2,Do2,q02,St2=parity_product_par(Dt,Do,q0,St,W2)
    T=2**(n+1)-1; ne=len(W['eps']); Pmax=(m+1)*2**ne+2**m*(m+1)+6*m+7*n+8
    ok=check_simulator(Dt2,Do2,q02,W2['V0'],W2['delta'],W2['letters'],W2['col'])[0] if check else None
    print(fam,m,n,'h',h,'#eps',ne,'T',T,'Pmax',Pmax,'P_dir',len(St)-h*T,'P_und',len(St2)-h*T,'T>=Pmax',T>=Pmax,'und_ok',ok)
run(['*'],1,5,True)
run(['*'],1,6,True)
run(['**'],2,6,True)
run(['0*','*1'],2,7,False)
