import sys, itertools, random
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
def Pmax(m,neps,n): return (m+1)*2**neps + 2**m*(m+1) + 6*m + 7*n + 8
def run(fam, m, n, check=False):
    M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
    Dt,Do,q0,st=build_D(W,S)
    T=2**(n+1)-1; P=len(st)-h*T; pm=Pmax(m,len(W['eps']),n)
    from collections import Counter
    kinds=Counter(x[0] for x in st)
    res=(fam,'h',h,'#eps',len(W['eps']),'n',n,'T',T,'|D|',len(st),'P',P,'Pmax',pm,'P<=Pmax',P<=pm, dict(kinds))
    if check:
        ok,np_,wit=check_simulator(Dt,Do,q0,W['V0'],W['delta'],W['letters'],W['col'])
        res=res+('D_ok',ok,np_)
    return res
def nmin(m,neps):
    n=1
    while 2**(n+1)-1 < Pmax(m,neps,n): n+=1
    return n
if __name__=="__main__":
 for fam,m in [(['0','1'],1),(['0'],1),(['1'],1),(['00','01','10','11'],2),(['0*','1*'],2),(['00','11'],2)]:
    M=min_dfa_of(fam,m); W=build_world(M,1); ne=len(W['eps'])
    n=nmin(m,ne)
    print(run(fam,m,n,check=(len(sys.argv)>1)))
