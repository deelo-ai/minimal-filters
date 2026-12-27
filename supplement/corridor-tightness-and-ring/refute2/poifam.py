# Random POI_n-closed chain families: check |max G| >= max(TB(T),B(T)) with T = true type set.
import sys, random, itertools
from math import comb
n=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3]))
V=range(n)
def C(a,b): return comb(a,b) if 0<=b<=a else 0
# POI maps as dicts
maps=[]
for k in range(0,n+1):
    for D in itertools.combinations(V,k):
        for R in itertools.combinations(V,k):
            maps.append(dict(zip(D,R)))
def img(S,m): return frozenset(m[x] for x in S if x in m)
def apply(K,m):
    out=set()
    for S in K:
        T=img(S,m)
        if T: out.add(T)
    return frozenset(out)
def is_chain(K):
    L=sorted(K,key=len)
    return all(L[i]<L[i+1] for i in range(len(L)-1))
def subs(K):
    L=list(K)
    for r in range(1,len(L)+1):
        for c in itertools.combinations(L,r): yield frozenset(c)
allsets=[frozenset(c) for k in range(1,n+1) for c in itertools.combinations(V,k)]
def closure(seed):
    G=set(frozenset([S]) for S in allsets)
    todo=list(seed)
    while todo:
        K=todo.pop()
        if K in G: continue
        if not is_chain(K): return None
        G.add(K)
        for m in maps:
            K2=apply(K,m)
            if K2 and K2 not in G: todo.append(K2)
        for K2 in subs(K):
            if K2 not in G: todo.append(K2)
    return G
def maxel(G):
    Gl=sorted(G,key=len,reverse=True); M=[]
    for K in Gl:
        if not any(K<K2 for K2 in M): M.append(K)
    return M
def bounds(T):
    p=[0]*(n+1)
    for (b,a) in T: p[b+a]+=1
    tb=0;bb=0
    for k in range(1,n+1):
        pk=p[k] if k<n else 0
        w=1 if k==1 else max(1,p[k-1])
        tb+=w*C(n-pk,k-pk)
        if k>=2: bb=max(bb,p[k-1]*comb(n,k))
    return tb,bb
viol=0;done=0
for t in range(trials):
    seed=[]
    for _ in range(random.randint(1,3)):
        L=random.randint(2,min(3,n)); 
        # random chain
        S=[]; cur=set(); perm=random.sample(range(n),n)
        sizes=sorted(random.sample(range(1,n+1),L))
        ch=frozenset(frozenset(perm[:s]) for s in sizes)
        seed.append(ch)
    G=closure(seed)
    if G is None: continue
    done+=1
    M=maxel(G)
    T=set()
    for K in G:
        if len(K)==2:
            U,W=sorted(K,key=len)
            if len(W)==len(U)+1:
                w=next(iter(W-U)); b=sum(1 for u in U if u<w); T.add((b,len(U)-b))
    tb,bb=bounds(T)
    if len(M)<max(tb,bb): viol+=1; print("VIOL",len(M),tb,bb,sorted(T))
print(f"n={n} families={done} violations={viol}")
