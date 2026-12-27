"""Single budget query (hinted, sound): is there a strict-SSO R1 simulator with k vertices?"""
import sys,time; sys.path.insert(0,'..')
from redC import build
from ssosolve import min_le
from cases import cases
from runE2 import extra_fn
from mycheck import valid
name,withy,which,k=sys.argv[1],sys.argv[2]=='y',sys.argv[3],int(sys.argv[4])
F,b=build(cases[name],1,which=='full',withy); ex,R=extra_fn(F,b); t=time.time()
r,G,it=min_le(F,k,'sso',extra=ex)
print(name,'y' if withy else 'n',which,'k',k,'SAT' if r else 'UNSAT','it',it,'%.0fs'%(time.time()-t),flush=True)
if r: print(' indep check',valid(F,G)[:4])
