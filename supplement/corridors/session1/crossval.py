import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import random, sys
from core import min_det
from sbsat import min_sb
random.seed(int(sys.argv[1])); bad=0
for it in range(int(sys.argv[2])):
    n=random.randint(2,4); m=random.randint(1,3); full=(1<<n)-1
    trans=[[random.randint(0,full) for v in range(n)] for y in range(m)]
    init=random.randint(1,full)
    ncol=random.randint(2,n)
    col=[random.randint(1,(1<<ncol)-1) if random.random()<0.3 else 1<<random.randrange(ncol) for v in range(n)]
    a=min_det(trans,init,col); b=min_sb(trans,init,col)
    if a!=b: bad+=1; print("MISMATCH",trans,init,col,a,b)
print("crossval done, mismatches:",bad)
