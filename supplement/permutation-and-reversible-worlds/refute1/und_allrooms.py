# README.md 2.5 says EVERY room gets par closets; code adds them only to clock (lam) rooms. Test the literal version.
import sys
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
def add_par_all(W2):
    V=list(W2['V']); col=list(W2['col']); d2={x:dict(d) for x,d in W2['delta'].items()}
    d2['par^0']={}; d2['par^1']={}; tau=W2['tau']
    for v,name in enumerate(W2['V']):
        if ('p' in name or 't' in name) and 'sink' not in name and 'sinkK' not in name and 'sinkk' not in name:
            for p in (0,1):
                s=len(V); V.append(('par',v,p)); col.append(frozenset([1 if p==tau[v]%2 else 0]))
                d2['par^%d'%p][v]=s; d2['par^%d'%p][s]=v
    W3=dict(W2); W3['V']=V; W3['col']=col; W3['delta']=d2; W3['letters']=W2['letters']+['par^0','par^1']; return W3
fam=['0','1']; m=1; n=1
M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
W3=add_par_all(undirected(W))
Dt,Do,q0,St=build_D(W,S)
Dt2,Do2,q02,St2=parity_product_par(Dt,Do,q0,St,W3)
ok,np_,wit=check_simulator(Dt2,Do2,q02,W3['V0'],W3['delta'],W3['letters'],W3['col'])
print('literal every-room version: code simulator ok?',ok,'witness',wit and (St2[wit[0]], sorted(W3['V'][v] for v in wit[1])[:6]))
