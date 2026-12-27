import random, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n)
def sh(S): return ''.join(str(i) for i in range(n) if S>>i&1)
shown=0
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,12))]
    fam=lib.close(seeds); mx=lib.maxel(fam)
    O={}
    for x in range(n):
        A,B,a,b=lib.AB(fam,mx,x); O[x]=len(A&B)
    if max(O.values())>0 and shown<6:
        shown+=1
        print('O',O,'m',len(mx))
        for K in sorted(mx,key=lambda K:(len(K),sorted(K))):
            print('   ',[sh(S) for S in sorted(K,key=lambda S:bin(S).count('1'))])
