import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import itertools, sys, random
from core import *
n=int(sys.argv[1]); m=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4])
random.seed(seed)
full=(1<<n)-1
bm=0
col=[1<<v for v in range(n)]
for it in range(trials):
    trans=[[random.randint(0,full) if random.random()<0.7 else (1<<random.randrange(n)) for v in range(n)] for y in range(m)]
    init=1 if random.random()<0.5 else random.randint(1,full)
    st,_=reach(trans,init)
    if len(st)<=bm: continue
    k=min_det(trans,init,col,lo=max(1,bm))
    if k>bm:
        bm=k; print(it,k,len(st),trans,init,flush=True)
print("best",bm)
