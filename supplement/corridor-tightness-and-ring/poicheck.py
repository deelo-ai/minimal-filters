# brute-force cross-check of the POI counting bound on random POI-closed families
import random, sys
from poi import closure_max_poi, poi_gens
from poibound import bound2
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
pc=lambda S:bin(S).count('1'); gens=poi_gens(n)
def rc():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(1,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
viol=0
for t in range(T):
    mx=closure_max_poi(n,[rc() for _ in range(random.randint(1,3))],gens)
    Ty=set()
    for K in mx:
        K=sorted(K,key=pc)
        for i in range(len(K)):
            for j in range(i+1,len(K)):
                U,W=K[i],K[j]
                el=[x for x in range(n) if U>>x&1]
                for w in range(n):
                    if W>>w&1 and not U>>w&1:
                        r=sum(1 for x in el if x<w)
                        # all restrictions: (r',a') with r'<=r, a'<=|U|-r
                        for rr in range(r+1):
                            for aa in range(len(el)-r+1):
                                if rr+aa>=1: Ty.add((rr,aa))
    b=bound2(n,frozenset(Ty))
    if len(mx)<b: viol+=1; print("VIOLATION",len(mx),b,sorted(Ty))
print(f"n={n}: {T} random POI-closed families, bound violations: {viol}")
