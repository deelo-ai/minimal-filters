# single decision run: python3 single.py model n colours k
import sys,time
from mu import *
from fam import G,U,two,idc
from poi import poi_gens,pid_gens,popi_gens
from models import models
which=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; k=int(sys.argv[4])
L={'G':G,'U':U,'poi':poi_gens,'pid':pid_gens}.get(which)
L=L(n) if L else models(n)[which]
cols=two(n) if cm=='2c' else idc(n)
t=time.time(); data=build(n,L,(1<<n)-1,cols)
print(which,n,cm,'reach',len(data[0]),'cands',len(data[2]),'built %.1fs'%(time.time()-t),flush=True)
r,_=solve(n,L,(1<<n)-1,cols,k,data)
print(which,n,cm,'k=%d'%k,'SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
