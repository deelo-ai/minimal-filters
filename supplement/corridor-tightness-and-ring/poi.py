# POI_n (line 0<1<...<n-1): generators = all order-preserving partial injections of rank n-1
import random, sys, itertools
def poi_gens(n):
    gens=[]
    for p in range(n):
        for q in range(n):
            dom=[i for i in range(n) if i!=p]; img=[i for i in range(n) if i!=q]
            gens.append(dict(zip(dom,img)))
    return gens
def apply(K,g):
    out=set()
    for S in K:
        T=0
        for i,j in g.items():
            if S>>i&1: T|=1<<j
        if T: out.add(T)
    return frozenset(out)
def closure_max_poi(n,seeds,gens=None):
    gens=gens or poi_gens(n)
    allc=set(frozenset(K) for K in seeds)|{frozenset([S]) for S in range(1,1<<n)}
    st=list(allc)
    while st:
        K=st.pop()
        for g in gens:
            R=apply(K,g)
            if R and R not in allc: allc.add(R); st.append(R)
    L=sorted(allc,key=len,reverse=True); mx=[]
    for c in L:
        if not any(c<=m for m in mx): mx.append(c)
    return mx
if __name__=='__main__':
    n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    pc=lambda S:bin(S).count('1'); gens=poi_gens(n)
    def rc():
        perm=list(range(n)); random.shuffle(perm)
        k=random.randint(2,n)
        cuts=sorted(random.sample(range(1,k+1),random.randint(2,k)))
        return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
    worst=10**9
    for t in range(T):
        mx=closure_max_poi(n,[rc() for _ in range(random.randint(1,3))],gens)
        tops={max(K,key=pc) for K in mx}
        worst=min(worst,len(tops))
        if len(tops)<2**(n-1): print("few tops",len(tops),len(mx))
    print(n,"min #distinct tops",worst,"vs 2^(n-1)",2**(n-1))
