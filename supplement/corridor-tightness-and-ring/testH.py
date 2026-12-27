import sys, random
from lib import *
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
FULL=(1<<n)-1
def rand_chain():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(1,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
    K=tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
    return K
mins=10**9; cnt=0
for t in range(T):
    seeds=[rand_chain() for _ in range(random.randint(1,30))]
    mx=closure_max(n,seeds)
    phi=sum(min(len(K),2) for K in mx)
    mins=min(mins,phi-(2**n-1))
    if phi<2**n-1: cnt+=1; print("H' FAILS",phi,len(mx),[[bin(S)[2:] for S in K] for K in mx] if n<=4 else '')
print("n",n,"min slack Phi-(2^n-1):",mins,"fails",cnt)
