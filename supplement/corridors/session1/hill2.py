"""Search for filters with all 2^n-1 info states reachable and min(F)=2^n-1 over a fixed alphabet.
Candidate = |Reach|=2^n-1; we try decide(2^n-2) with a conflict budget; SAT => rejected."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys, random, time
from core import *
from pysat.solvers import Solver
n=int(sys.argv[1]); m=int(sys.argv[2]); secs=float(sys.argv[3]); seed=int(sys.argv[4]); cm=sys.argv[5]
random.seed(seed)
full=(1<<n)-1
col=[1<<v for v in range(n)] if cm=="id" else [1]+[2]*(n-1)
from certify import certify
t0=time.time(); tried=0; rej=0
seen=set()
while time.time()-t0<secs:
    trans=[[random.randint(0,full) for v in range(n)] for y in range(m)]
    init=1
    cur=len(reach(trans,init)[0])
    for step in range(400):
        if cur==full: break
        t2=[r[:] for r in trans]
        y=random.randrange(m); v=random.randrange(n); t2[y][v]^=1<<random.randrange(n)
        c2=len(reach(t2,init)[0])
        if c2>=cur: trans,cur=t2,c2
    if cur<full: continue
    key=str(trans)
    if key in seen: continue
    seen.add(key); tried+=1
    # quick: find any simulator with full-1 states?
    ok,_=decide(trans,init,col,full-1,budget=int(sys.argv[6]) if len(sys.argv)>6 else 20000)
    if ok: rej+=1; continue
    print("CANDIDATE (budget exhausted)" if ok is None else "UNSAT min=2^n-1", trans,flush=True)
print("tried",tried,"rejected",rej)
