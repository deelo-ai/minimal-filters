import random, sys
def rot(n,S): return ((S<<1)|(S>>(n-1)))&((1<<n)-1)
def slide(n,S):
    # b: 0 -> crash, 1 -> 0, i -> i (i>=2)
    out=0
    for i in range(1,n):
        if S>>i&1: out|= (1<<0) if i==1 else (1<<i)
    return out
def apply(K,f): return frozenset(x for x in (f(S) for S in K) if x)
def closure_max_popi(n,seeds):
    letters=[lambda S:rot(n,S), lambda S:slide(n,S)]
    allc=set(frozenset(K) for K in seeds)|{frozenset([S]) for S in range(1,1<<n)}
    st=list(allc)
    while st:
        K=st.pop()
        for f in letters:
            R=apply(K,f)
            if R and R not in allc: allc.add(R); st.append(R)
    L=sorted(allc,key=len,reverse=True); mx=[]
    for c in L:
        if not any(c<=m for m in mx): mx.append(c)
    return mx
if __name__=='__main__':
    n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    def rc():
        perm=list(range(n)); random.shuffle(perm)
        k=random.randint(2,n)
        cuts=sorted(random.sample(range(1,k+1),random.randint(2,k)))
        return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
    fails=0; minm=10**9
    for t in range(T):
        mx=closure_max_popi(n,[rc() for _ in range(random.randint(1,4))])
        minm=min(minm,len(mx))
        tops={max(K,key=lambda S:bin(S).count('1')) for K in mx}
        if len(tops)<(1<<n)-1: fails+=1
    print(n,"families",T,"min #max",minm,"families where some set is not a top:",fails)
