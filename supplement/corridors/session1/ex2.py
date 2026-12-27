import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import itertools, sys
from core import *
n=2
best={}
for m in [1,2,3]:
    bm=0;wit=None
    for tr in itertools.product(range(4), repeat=n*m):
        trans=[list(tr[y*n:(y+1)*n]) for y in range(m)]
        for init in [1,2,3]:
            st,_=reach(trans,init)
            if len(st)<=bm: continue
            k=min_det(trans,init,[1,2])
            if k>bm: bm=k;wit=(trans,init)
    print(m,bm,wit)
