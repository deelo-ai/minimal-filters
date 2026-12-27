import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys, random
from core import *
n=int(sys.argv[1]); m=int(sys.argv[2]); iters=int(sys.argv[3]); seed=int(sys.argv[4])
random.seed(seed)
full=(1<<n)-1
col=[1<<v for v in range(n)]
def score(trans,init):
    st,_=reach(trans,init)
    return st
def rnd():
    return [[random.randint(0,full) for v in range(n)] for y in range(m)], random.randint(1,full)
bestk=0
for restart in range(10**9):
    trans,init=rnd()
    st=score(trans,init); cur=len(st); curk=None
    stall=0
    while stall<300:
        t2=[r[:] for r in trans]; i2=init
        if random.random()<0.1: i2=random.randint(1,full)
        else:
            y=random.randrange(m); v=random.randrange(n); t2[y][v]^=1<<random.randrange(n)
        st2=score(t2,i2)
        if len(st2)>=cur:
            if len(st2)>cur: stall=0
            trans,init,cur=t2,i2,len(st2)
        stall+=1
        iters-=1
    if cur>bestk:
        k=min_det(trans,init,col,lo=bestk+1 if bestk else 1)
        if k>bestk:
            bestk=k; print(restart,k,cur,trans,init,flush=True)
    if iters<0: break
print("best",bestk)
