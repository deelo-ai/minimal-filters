"""Unhinted exact query (no symmetry breaking): strict-SSO R1 simulator with k vertices?"""
import os
import sys,time; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '../refute2'))
from redC import build
from ssosolve import min_le
from cases import cases
name,withy,which,k=sys.argv[1],sys.argv[2]=='y',sys.argv[3],int(sys.argv[4])
F,b=build(cases[name],1,which=='full',withy); t=time.time()
r,G,it=min_le(F,k,'sso')
print(name,which,'y' if withy else 'n','k',k,'SAT' if r else 'UNSAT','it',it,'%.0fs'%(time.time()-t),flush=True)
