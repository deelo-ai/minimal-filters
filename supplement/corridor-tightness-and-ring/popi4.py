import random, sys
from popi import *
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
def rc():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(2,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(2,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
best=None
for t in range(T):
    mx=closure_max_popi(n,[rc() for _ in range(random.randint(1,4))])
    c={}
    for S in range(1,1<<n): c[S]=sum(1 for K in mx if S in K)
    bysize=[sum(c[S] for S in c if bin(S).count('1')==k) for k in range(1,n+1)]
    if best is None or len(mx)<best[0]: best=(len(mx),bysize)
    print(len(mx),bysize, "max_k", max(bysize), "2^n-1",2**n-1) if t<8 else None
print("best",best)
