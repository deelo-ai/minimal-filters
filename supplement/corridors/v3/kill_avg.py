import random, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n); worst=None
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,14))]
    fam=lib.close(seeds); mx=lib.maxel(fam); m=len(mx)
    tot=0
    for x in range(n):
        A,B,a,b=lib.AB(fam,mx,x); tot+=m-a-b
    if worst is None or tot<worst[0]: worst=(tot,m)
print('worst sum_x (m-a_x-b_x):',worst)
