import random, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n)
def sh(S): return ''.join(str(i) for i in range(n) if S>>i&1)
shown=0
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,12))]
    fam=lib.close(seeds); mx=lib.maxel(fam)
    Vch=[K for K in mx if lib.FULL in K]
    bots=[min(K,key=lambda S:bin(S).count('1')) for K in Vch]
    for x in range(n):
        if not all(B_>>x&1 for B_ in bots): continue
        A,B,a,b=lib.AB(fam,mx,x)
        if A&B and shown<3:
            shown+=1
            print('x=',x,'overlap chains',[[sh(S) for S in sorted(K,key=lambda S:bin(S).count('1'))] for K in A&B])
            for K in sorted(mx,key=lambda K:(len(K),sorted(K))):
                print('   ',[sh(S) for S in sorted(K,key=lambda S:bin(S).count('1'))])
