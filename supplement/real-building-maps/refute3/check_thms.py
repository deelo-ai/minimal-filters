import random, itertools, sys, json
from minsim import minimum, beliefs
def comps(n, edges):
    p=list(range(n))
    def f(a):
        while p[a]!=a: p[a]=p[p[a]]; a=p[a]
        return a
    for x,y in edges: p[f(x)]=f(y)
    C={}
    for v in range(n): C.setdefault(f(v),[]).append(v)
    return list(C.values())
def adjset(edges):
    return {frozenset(e) for e in edges if e[0]!=e[1]}
def has_tri(n,edges):
    A=adjset(edges)
    return any(frozenset((a,b)) in A and frozenset((b,c)) in A and frozenset((a,c)) in A for a,b,c in itertools.combinations(range(n),3))
def strong_index(pairs):
    pairs=list(pairs)
    if not pairs: return 0
    def conf(p,q):
        if p&q: return True
        return any(frozenset((a,b)) in set(pairs) for a in p for b in q)
    m=len(pairs)
    for k in range(1,m+1):
        col=[None]*m
        def bt(i):
            if i==m: return True
            for c in range(k):
                if all(not(col[j]==c and conf(pairs[i],pairs[j])) for j in range(i)):
                    col[i]=c
                    if bt(i+1): return True
            col[i]=None
            return False
        if bt(0): return k
def pred1(n,edges):
    C=comps(n,edges); N3=sum(len(c) for c in C if len(c)>=3); N2=sum(1 for c in C if len(c)==2)
    return max(1,N3+N2)
def zone_pred(n,doors):
    silent=[(x,y) for x,y,i in doors if not i]
    Z=comps(n,silent); zid={v:k for k,c in enumerate(Z) for v in c}
    ed=[(zid[x],zid[y]) for x,y,i in doors if i]
    nz=len(Z)
    C=comps(nz,[e for e in ed])
    tot=0
    for c in C:
        cs=set(c); loop=any(a==b and a in cs for a,b in ed)
        if len(c)>=3 or loop: tot+=len(c)
        elif len(c)==2: tot+=1
    nl=[(a,b) for a,b in ed if a!=b]
    return max(1,tot), has_tri(nz,nl), nz, ed
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
bad=[]; cnt={'t1':0,'t2':0,'c1':0}
for it in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    n=random.randint(2,6); m=random.randint(1,9)
    edges=[]
    for _ in range(m):
        x,y=random.sample(range(n),2); edges.append((x,y))
    doors=[(x,y,1) for x,y in edges]
    tri=has_tri(n,edges)
    U,reach=minimum(n,doors,'union')
    if not tri:
        cnt['t1']+=1
        if U!=pred1(n,edges): bad.append(('T1prime',n,edges,U,pred1(n,edges)))
    else:
        if U<pred1(n,edges)+1: bad.append(('T1tri',n,edges,U))
    # Theorem 2
    C=comps(n,edges); G3=[v for c in C if len(c)>=3 for v in c]
    if G3:
        P=[p for p in adjset(edges) if next(iter(p)) in G3]
        pr=len(G3)+strong_index(P)+1
        L,_=minimum(n,doors,'exact')
        cnt['t2']+=1
        if L!=pr: bad.append(('T2',n,edges,L,pr))
    # Corollary 1
    inst=[(x,y,random.random()<0.6) for x,y in edges]
    if any(i for _,_,i in inst):
        p,ztri,nz,ed=zone_pred(n,inst)
        if not ztri:
            U2,_=minimum(n,inst,'union'); cnt['c1']+=1
            if U2!=p: bad.append(('C1',n,inst,U2,p,ed))
print(cnt, len(bad))
for b in bad[:15]: print(b)
