import sys, random
from lib import *
from split import maxof
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
def phi(mx): return sum(min(len(K),2) for K in mx)
def parts(mx,y):
    b=1<<y
    minus=[frozenset(S for S in K if not S&b) for K in mx]
    plus=[frozenset(S&~b for S in K if S&b and S!=b) for K in mx]
    return maxof(minus), maxof(plus)
def rand_chain():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(1,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
allfail=0; somefail=0
for t in range(T):
    seeds=[rand_chain() for _ in range(random.randint(1,30))]
    mx=closure_max(n,seeds); P=phi(mx)
    ok=[]
    for y in range(n):
        md,ml=parts(mx,y)
        ok.append(P>=phi(md)+phi(ml)+1)
    if not all(ok): somefail+=1
    if not any(ok): allfail+=1; print("ALL FAIL",[[bin(S)[2:] for S in K] for K in mx])
print(n,"families where some y fails",somefail,"all y fail",allfail)
