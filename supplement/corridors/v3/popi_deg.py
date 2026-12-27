import random, sys, itertools
from mu import post
from fam import G
n=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3]))
FULL=(1<<n)-1; L=G(n)
def img(K,l): return frozenset(z for z in (post(l,S) for S in K) if z)
def downclose(fam):
    out=set()
    for K in fam:
        Lk=list(K)
        for r in range(1,len(Lk)+1):
            for c in itertools.combinations(Lk,r): out.add(frozenset(c))
    return out
def close(seeds):
    fam=downclose(set(seeds)|{frozenset([S]) for S in range(1,FULL+1)})
    while True:
        new=set(img(K,l) for K in fam for l in L)-{frozenset()}-fam
        if not new: return fam
        fam|=downclose(new)
def randchain():
    perm=list(range(n)); random.shuffle(perm)
    cuts=sorted(random.sample(range(1,n+1),random.randint(2,n)))
    S=0;K=[];prev=0
    for c in cuts:
        for i in perm[prev:c]: S|=1<<i
        K.append(S); prev=c
    return frozenset(K)
worst=0; worstm=None; mins=[]
for t in range(trials):
    seeds=[randchain() for _ in range(random.randint(1,3))]
    fam=close(seeds)
    mx=[K for K in fam if not any((K|{S}) in fam for S in range(1,FULL+1) if S not in K)]
    deg={}
    for K in mx:
        for S in K: deg[S]=deg.get(S,0)+1
    mxm=[K for K in mx if FULL not in K]
    for K in mxm:
        v=sum(1/deg[S] for S in K)
        if v>worst: worst=v; worstK=K
    mins.append(len(mx))
print('max over maximal K (V not in K) of sum 1/deg:',worst,'  min m seen',min(mins),'2^n-1=',FULL)
