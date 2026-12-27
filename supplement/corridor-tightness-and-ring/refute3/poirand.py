import itertools, random, sys
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
V=range(n)
maps=[]
for r in range(1,n+1):
    for D in itertools.combinations(V,r):
        for I in itertools.combinations(V,r):
            maps.append(dict(zip(D,I)))
def app(K,f):
    R=frozenset(frozenset(f[x] for x in S if x in f) for S in K)
    return frozenset(S for S in R if S)
def sub_chains(K):
    L=list(K); out=set()
    for r in range(1,len(L)+1):
        for c in itertools.combinations(L,r): out.add(frozenset(c))
    return out
allsets=[frozenset(c) for r in range(1,n+1) for c in itertools.combinations(V,r)]
def randchain():
    S=set(); ch=[]
    perm=list(V); random.shuffle(perm)
    cut=sorted(random.sample(range(1,n+1),random.randint(1,min(3,n))))
    return frozenset(frozenset(perm[:c]) for c in cut)
viol=0; tested=0
for t in range(T):
    G=set(frozenset([S]) for S in allsets)
    todo=[randchain() for _ in range(random.randint(1,3))]
    while todo:
        K=todo.pop()
        if K in G: continue
        for K2 in sub_chains(K):
            if K2 not in G:
                G.add(K2)
                for f in maps:
                    R=app(K2,f)
                    if R and R not in G: todo.append(R)
    M=[K for K in G if not any(K<K2 for K2 in G)]
    # types
    types=set()
    for K in G:
        if len(K)==2:
            U,W=sorted(K,key=len)
            if len(W)==len(U)+1:
                w=next(iter(W-U)); b=sum(1 for x in U if x<w); types.add((b,len(U)-b))
    p=[0]*(n+1)
    for (b,a) in types: p[b+a]+=1
    TB=sum((1 if k==1 else max(1,p[k-1]))*C(n-(p[k] if k<n else 0),k-(p[k] if k<n else 0)) for k in range(1,n+1))
    B=max(p[k-1]*comb(n,k) for k in range(2,n+1))
    # down-set check
    ds=all(((b-1,a) in types or b==0 or (b-1,a)==(0,0)) and ((b,a-1) in types or a==0 or (b,a-1)==(0,0)) for (b,a) in types)
    tested+=1
    if len(M)<max(TB,B) or not ds: viol+=1; print("VIOL",len(M),TB,B,sorted(types),ds)
    if len(M)<2**(n-1): print("BELOW 2^(n-1)!",len(M))
print("n",n,"tested",tested,"violations",viol)
