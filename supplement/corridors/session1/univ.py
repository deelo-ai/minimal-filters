import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import itertools, sys, time
from core import *
n=int(sys.argv[1])
full=(1<<n)-1
letters=[list(t) for t in itertools.product(range(full+1), repeat=n)]
# transpose to trans[y][v]
trans=letters
col=[1<<v for v in range(n)]
for init in range(1,full+1):
    t=time.time()
    k=min_det(trans,init,col)
    print("n",n,"init",bin(init),"|Y|",len(trans),"min",k,"time %.1f"%(time.time()-t),flush=True)
