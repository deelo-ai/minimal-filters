# independent filter definitions: each filter = (n, letters: list of list-of-successor-sets, V0 set, colours list of sets)
from itertools import combinations
def U(n, cm):
    a=[{(i+1)%n} for i in range(n)]
    b=[{1},{0}]+[{i} for i in range(2,n)]
    d=[set()]+[{i} for i in range(1,n)]
    return n,[a,b,d],set(range(n)),colour(n,cm)
def G(n, cm):
    a=[{(i+1)%n} for i in range(n)]
    b=[set(),{0}]+[{i} for i in range(2,n)]
    return n,[a,b],set(range(n)),colour(n,cm)
def Wp(n, cm):
    a=[{(i+1)%n} for i in range(n)]
    b=[{1},{0}]+[{i} for i in range(2,n)]
    e=[{0,1},set()]+[{i} for i in range(2,n-1)]+[set()]
    return n,[a,b,e],set(range(n)),colour(n,cm)
def Kill(n):
    L=[]
    for r in range(0,n+1):
        for D in combinations(range(n),r):
            L.append([{i} if i in D else set() for i in range(n)])
    return n,L,set(range(n)),colour(n,'id')
def colour(n,cm):
    return [{v} for v in range(n)] if cm=='id' else [{0}]+[{1}]*(n-1)
def post(L,S):
    r=set()
    for v in S: r|=L[v]
    return frozenset(r)
def reach(F):
    n,Ls,V0,c=F
    R=[frozenset(V0)]; seen=set(R); i=0
    while i<len(R):
        for L in Ls:
            T=post(L,R[i])
            if T and T not in seen: seen.add(T); R.append(T)
        i+=1
    return R
def cols(F,S):
    r=set()
    for v in S: r|=F[3][v]
    return r
