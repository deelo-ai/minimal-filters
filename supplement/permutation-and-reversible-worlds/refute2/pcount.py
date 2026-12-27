import sys
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
from collections import Counter
def run(fam,m,n,check=False):
    M=min_dfa_of(fam,m); W=build_world(M,n)
    h,S=min_hitting(fam,m)
    Dt,Do,q0,st=build_D(W,S)
    T=2**(n+1)-1; ne=len(W['eps'])
    Pmax=(m+1)*2**ne+2**m*(m+1)+6*m+7*n+8
    P=len(st)-h*T
    ok=None
    if check: ok=check_simulator(Dt,Do,q0,W['V0'],W['delta'],W['letters'],W['col'])[0]
    print(fam,'m',m,'n',n,'h',h,'#eps',ne,'|D|',len(st),'P',P,'Pmax',Pmax,'T',T,'P>Pmax',P>Pmax,'T>=Pmax',T>=Pmax,'ok',ok, Counter(x[0] for x in st))
for n in range(1,7):
    run(['*'],1,n, check=(n<=4))
for n in range(3,7):
    run(['**'],2,n)
