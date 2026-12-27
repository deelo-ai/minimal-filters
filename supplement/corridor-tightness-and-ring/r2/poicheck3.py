# Check |max G| >= max(TB,B,HB) on random POI-closed families, with the true type set of each family.
import random, sys
sys.path.insert(0,'..')
from poi import closure_max_poi, poi_gens
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
pc=lambda S:bin(S).count('1'); gens=poi_gens(n)
def rc():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(1,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
def bounds(Ty):
    p=[0]*(n+1)
    for (b,a) in Ty: p[b+a]+=1
    def term(k):
        pk=p[k] if k<n else 0
        w=1 if k==1 else max(1,p[k-1])
        return w*C(n-pk,k-pk)
    TB=sum(term(k) for k in range(1,n+1))
    B=max(p[k-1]*comb(n,k) for k in range(2,n+1))
    HB=max(sum(term(j) for j in range(1,k))+max(1,p[k-1])*comb(n,k) for k in range(2,n+1))
    return TB,B,HB
viol=0; tight=0; hist={}
for t in range(T):
    mx=closure_max_poi(n,[rc() for _ in range(random.randint(1,int(sys.argv[4]) if len(sys.argv)>4 else 3))],gens)
    Ty=set()
    for K in mx:
        K=sorted(K,key=pc)
        for i in range(len(K)):
            for j in range(i+1,len(K)):
                U,W=K[i],K[j]; el=[x for x in range(n) if U>>x&1]
                for w in range(n):
                    if W>>w&1 and not U>>w&1:
                        r=sum(1 for x in el if x<w); Ty.add((r,len(el)-r))
    # check down-set property (T1) directly
    for (b,a) in list(Ty):
        if b>0 and b-1+a>=1 and (b-1,a) not in Ty: print("T1 fail"); viol+=1
        if a>0 and b+a-1>=1 and (b,a-1) not in Ty: print("T1 fail"); viol+=1
    TB,B,HB=bounds(Ty); bd=max(TB,B,HB)
    if len(mx)<bd: viol+=1; print("VIOLATION",len(mx),TB,B,HB,sorted(Ty))
    if len(mx)==bd: tight+=1
print(f"n={n}: {T} random POI-closed families; violations of T1 or |M|>=max(TB,B,HB): {viol}; families meeting the bound exactly: {tight}")
