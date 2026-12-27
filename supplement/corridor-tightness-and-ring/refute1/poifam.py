# Own check of T1-T4 and |max G| >= max(TB,B) on random POI_n-closed chain families.
import random, sys, itertools
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
n=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3]))
FULL=(1<<n)-1
maps=[]
for k in range(1,n+1):
    for D in itertools.combinations(range(n),k):
        for E in itertools.combinations(range(n),k):
            maps.append(dict(zip(D,E)))
def img(S,m):
    r=0
    for x,y in m.items():
        if S>>x&1: r|=1<<y
    return r
def close(gens):
    seen=set(); stack=list(gens)
    while stack:
        K=stack.pop()
        if K in seen: continue
        seen.add(K)
        for m in maps:
            K2=frozenset(x for x in (img(S,m) for S in K) if x)
            if K2 and K2 not in seen: stack.append(K2)
    return seen
def subchains(K):
    L=list(K)
    for r in range(1,len(L)+1):
        for c in itertools.combinations(L,r): yield frozenset(c)
def ischain(K):
    L=sorted(K,key=lambda s:bin(s).count('1'))
    return all((L[i]&L[i+1])==L[i] for i in range(len(L)-1))
viol=0; stats=[]
for t in range(trials):
    gens=[frozenset([S]) for S in range(1,FULL+1)]
    # random chains
    for _ in range(random.randint(0,3)):
        S=random.randint(1,FULL); chain=[S]
        while chain[-1]!=FULL and random.random()<0.7:
            out=[i for i in range(n) if not chain[-1]>>i&1]
            chain.append(chain[-1]|(1<<random.choice(out)))
        gens.append(frozenset(chain))
    G=close(gens)
    assert all(ischain(K) for K in G), "nonchain"
    # down-close
    Gd=set()
    for K in G:
        for s in subchains(K): Gd.add(s)
    M=[K for K in Gd if not any(K<K2 for K2 in Gd)]
    # check closure of Gd
    # types
    T=set()
    for K in Gd:
        if len(K)==2:
            a,b=sorted(K,key=lambda s:bin(s).count('1'))
            d=b&~a
            if bin(d).count('1')==1:
                w=d.bit_length()-1
                bb=sum(1 for i in range(n) if a>>i&1 and i<w); aa=bin(a).count('1')-bb
                T.add((bb,aa))
    # T1 down-set
    for (b,a) in T:
        for (b2,a2) in [(b-1,a),(b,a-1)]:
            if b2>=0 and a2>=0 and b2+a2>=1 and (b2,a2) not in T: viol+=1; print("T1 viol",T)
    p=[0]*(n+1)
    for (b,a) in T: p[b+a]+=1
    # T3: FT sets are tops of every chain containing them (in Gd)
    def inFT(S):
        el=[i for i in range(n) if S>>i&1]; k=len(el)
        for r in range(k+1):
            if (r,k-r) in T:
                lo=el[r-1]+1 if r>0 else 0; hi=el[r]-1 if r<k else n-1
                if hi>=lo: return False
        return True
    for K in M:
        top=max(K,key=lambda s:bin(s).count('1'))
        for S in K:
            if S!=top and inFT(S): viol+=1; print("T3 viol")
    # T4 / TB brute
    TB=0
    for S in range(1,FULL+1):
        if inFT(S):
            k=bin(S).count('1')
            cnt=sum(1 for K in M if max(K,key=lambda s:bin(s).count('1'))==S)
            need=max(1,p[k-1]) if k>=2 else 1
            if cnt<need: viol+=1; print("T4 viol")
            TB+=need
    B=max([p[k-1]*C(n,k) for k in range(2,n+1)]+[0])
    if len(M)<max(TB,B): viol+=1; print("bound viol",len(M),TB,B)
    stats.append((len(M),max(TB,B),tuple(p[1:n])))
print("n",n,"trials",trials,"violations",viol,"min|M|",min(s[0] for s in stats),"distinct p",len(set(s[2] for s in stats)))
