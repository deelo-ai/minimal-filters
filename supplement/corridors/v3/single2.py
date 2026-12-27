# like single.py but with native cardinality (minicard / gluecard4)
import sys,time
from mu import *
from fam import G,U,two,idc
from poi import poi_gens,pid_gens
from models import models
from pysat.solvers import Solver
which=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; k=int(sys.argv[4]); sname=sys.argv[5] if len(sys.argv)>5 else 'gluecard4'
L={'G':G,'U':U,'poi':poi_gens,'pid':pid_gens}.get(which)
L=L(n) if L else models(n)[which]
cols=two(n) if cm=='2c' else idc(n)
V0=(1<<n)-1
t=time.time(); R,bad,fams=build(n,L,V0,cols)
fs=set(fams); N=len(fams)
X={K:i+1 for i,K in enumerate(fams)}; Mx={K:N+i+1 for i,K in enumerate(fams)}
s=Solver(name=sname)
s.add_clause([X[frozenset([V0])]])
for K in fams:
    if len(K)>1:
        for S in K: s.add_clause([-X[K],X[K-{S}]])
    for l in L:
        img=frozenset(z for z in (post(l,S) for S in K) if z)
        if img and img!=K: s.add_clause([-X[K],X[img]] if img in fs else [-X[K]])
    ext_=[X[K|{S}] for S in R if S not in K and (K|{S}) in fs]
    s.add_clause([-X[K],Mx[K]]+ext_)
s.add_atmost([Mx[K] for K in fams],k)
print(which,n,cm,'cands',N,'encoded %.1fs'%(time.time()-t),flush=True)
r=s.solve()
print(which,n,cm,'k=%d'%k,'SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
