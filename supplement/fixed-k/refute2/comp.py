import itertools, math, random
def is_cover_free(fam,r):
    for i,A in enumerate(fam):
        others=[B for j,B in enumerate(fam) if j!=i]
        for m in range(1,min(r,len(others))+1):
            for sub in itertools.combinations(others,m):
                if A <= frozenset().union(*sub): return False
    return len(set(fam))==len(fam) and all(fam)
def greedy_6a(N,r):
    if N==1: return 1,[frozenset([0])]
    t=math.ceil(math.log2(N)); w=r*(t-1)+1; l=math.ceil(2*math.e*r*r*t)
    kept=[]
    for A in itertools.combinations(range(l),w):
        A=frozenset(A)
        if all(len(A&B)<t for B in kept):
            kept.append(A)
            if len(kept)==N: return l,kept
    return l,None
def small_cf(N,r,rng,tries=4000):
    if N==1: return 1,[frozenset([0])]
    for l in range(1,40):
        for w in range(1,l+1):
            for _ in range(tries//l):
                pool=list(itertools.combinations(range(l),w))
                if len(pool)<N: break
                fam=[frozenset(x) for x in rng.sample(pool,N)]
                if is_cover_free(fam,r): return l,fam
def compress(F,code_fn):
    V0,trans,col,Y=F
    assert len(V0)==1
    for (v,y),T in trans.items(): assert len(T)==1
    banks={}
    for v in col: banks.setdefault(col[v],[]).append(v)
    r=1
    for y in Y:
        for b,vs in banks.items():
            r=max(r,sum(1 for v in vs if (v,y) in trans))
    allc=frozenset().union(*col.values())
    kap={}; ncol={'J':allc}; ntr={}
    for b,vs in banks.items():
        l,fam=code_fn(len(vs),r)
        for v,A in zip(vs,fam): kap[v]=frozenset((b,i) for i in A)
        for i in range(l): ncol[(b,i)]=b
    for y in Y: ntr[('J',y)]=frozenset(['J'])
    for b,vs in banks.items():
        bits=[x for x in ncol if x!='J' and x[0]==b]
        for y in Y:
            D=[v for v in vs if (v,y) in trans]
            for bit in bits:
                O=[v for v in D if bit in kap[v]]
                if not O: ntr[(bit,y)]=frozenset(['J'])
                elif len(O)==1:
                    (vp,)=trans[(O[0],y)]; ntr[(bit,y)]=kap[vp]
    (v0,)=V0
    return (set(kap[v0]),ntr,ncol,Y),r,kap
def merge(F):
    V0,trans,col,Y=F
    if len(V0)==1: return F
    trans=dict(trans); col=dict(col); m=('merged',)
    col[m]=frozenset().union(*[col[v] for v in V0])
    for y in Y:
        T=frozenset().union(*[trans.get((v,y),frozenset()) for v in V0])
        if T: trans[(m,y)]=T
    return ({m},trans,col,Y)
