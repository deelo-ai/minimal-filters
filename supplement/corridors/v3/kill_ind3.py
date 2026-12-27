import random, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n); bad=0; cnt=0
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,12))]
    fam=lib.close(seeds); mx=lib.maxel(fam); m=len(mx)
    for x in range(n):
        A,B,a,b=lib.AB(fam,mx,x)
        O=len(A&B); cnt+=1
        if m < a+b: bad+=1; print('m<a+b', m,len(A),len(B),a,b,O)
print('pairs',cnt,'violations of m>=a+b for that x:',bad)
