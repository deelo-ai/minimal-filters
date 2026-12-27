"""Validate the symmetry-breaking hint: exact minima with and without it must agree."""
import sys,time; sys.path.insert(0,'..')
from redC import build
from ssosolve import min_le
from cases import cases
from runE2 import extra_fn
name,withy,which=sys.argv[1],sys.argv[2]=='y',sys.argv[3]
F,b=build(cases[name],1,which=='full',withy); ex,R=extra_fn(F,b)
res={}
for hint in (True,False):
    t=time.time()
    for k in range(R,F['n']+1):
        if min_le(F,k,'sso',extra=ex if hint else None)[0]: res[hint]=k; break
    print(name,which,'y' if withy else 'n','hint',hint,'min',res[hint],'%.0fs'%(time.time()-t),flush=True)
print('AGREE' if res[True]==res[False] else 'DISAGREE')
