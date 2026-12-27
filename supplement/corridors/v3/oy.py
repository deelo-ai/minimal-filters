import random, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n)
from collections import Counter
c=Counter()
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,14))]
    fam=lib.close(seeds); mx=lib.maxel(fam); mxs=set(mx)
    for y in range(n):
        A,B,a,b=lib.AB(fam,mx,y); O=len(A&B)
        singmax = frozenset([1<<y]) in mxs
        # does y lie in a chain {y} < something?
        c[(O>0, singmax)]+=1
print(c)
