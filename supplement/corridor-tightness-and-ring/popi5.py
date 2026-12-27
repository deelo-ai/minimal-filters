import random, sys
from popi import *
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
def rc():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(2,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(2,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
badfam=0
for t in range(T):
    mx=closure_max_popi(n,[rc() for _ in range(random.randint(1,4))])
    good=set()
    for K in mx:
        if any(bin(S).count('1')==1 for S in K):
            for S in K: good.add(S)
    bad=[S for S in range(1,1<<n) if S not in good]
    if bad: badfam+=1; print("bad sets", [bin(S) for S in bad][:5])
print(n,"families with a set not lying in any chain with a singleton:",badfam,"of",T)
