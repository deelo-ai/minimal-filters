import random, sys
from kill_ind_lib import *
from hall import matching
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n); fo=0; fe=0
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,14))]
    fam=lib.close(seeds); mx=lib.maxel(fam)
    odd=[S for S in range(1,lib.FULL+1) if bin(S).count('1')%2==1]
    adj=[[i for i,K in enumerate(mx) if S in K] for S in odd]
    if matching(adj,len(odd))<len(odd): fo+=1
print('odd-set Hall failures',fo,'of',trials)
