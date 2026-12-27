# test inductive decomposition for restriction-closed chain families
import random, itertools, sys
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
FULL=(1<<n)-1
def restrict(K,D): return frozenset(S&D for S in K if S&D)
def downclose(fam):
    out=set()
    for K in fam:
        L=list(K)
        for r in range(1,len(L)+1):
            for c in itertools.combinations(L,r): out.add(frozenset(c))
    return out
def close(seed_chains):
    fam=set(seed_chains)|{frozenset([S]) for S in range(1,FULL+1)}
    fam=downclose(fam)
    while True:
        new=set()
        for K in fam:
            for D in range(1,FULL+1):
                R=restrict(K,D)
                if R and R not in fam: new.add(R)
        if not new: return fam
        fam|=downclose(new)
def maxel(fam):
    return [K for K in fam if not any((K|{S}) in fam for S in range(1,FULL+1) if S not in K)]
def randchain():
    perm=list(range(n)); random.shuffle(perm)
    # random ordered partition prefix
    cuts=sorted(random.sample(range(1,n+1),random.randint(1,n)))
    S=0; K=[]; prev=0
    for c in cuts:
        for i in perm[prev:c]: S|=1<<i
        K.append(S); prev=c
    return frozenset(K)
worst=None; hist={}
for t in range(trials):
    seeds=[randchain() for _ in range(random.randint(0,12))]
    fam=close(seeds); mx=maxel(fam); m=len(mx)
    best=-10**9
    for x in range(n):
        bx=1<<x
        gnot=[K for K in fam if not any(S&bx for S in K)]
        gx=set(frozenset(S&~bx for S in K if S&~bx) for K in fam if all(S&bx for S in K))
        gx.discard(frozenset())
        a=len([K for K in gnot if not any((K|{S}) in fam for S in range(1,FULL+1) if not S&bx and S not in K)])
        b=len([K for K in gx if not any((K|{S}) in gx for S in range(1,FULL+1) if not S&bx and S not in K)])
        best=max(best, m-(a+b))
    hist[(m,best)]=hist.get((m,best),0)+1
    if worst is None or best<worst: worst=best
print('worst slack',worst)
print(sorted(hist.items()))
