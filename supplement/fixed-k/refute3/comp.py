import itertools,random
from core import Filt
def cover_free(fam,r):
    fam=[frozenset(x) for x in fam]
    if len(set(fam))<len(fam) or any(not x for x in fam): return False
    for i,A in enumerate(fam):
        others=[B for j,B in enumerate(fam) if j!=i]
        for m in range(1,min(r,len(others))+1):
            for sub in itertools.combinations(others,m):
                if A<=frozenset().union(*sub): return False
    return True
def find_codes(Nn,r,rng,l0=1):
    l=l0
    while True:
        for _ in range(300):
            w=rng.randint(1,l)
            allw=list(itertools.combinations(range(l),w))
            if len(allw)<Nn: continue
            fam=rng.sample(allw,Nn)
            if cover_free(fam,r): return l,fam
        l+=1
def compress(F,rng):
    # F deterministic, single initial vertex
    (v0,)=tuple(F.V0); Vs=set(v for v in F.col)
    banks={}
    for v in Vs: banks.setdefault(F.col[v],[]).append(v)
    r=1
    for y in F.Y:
        for beta,L in banks.items():
            r=max(r,sum(1 for v in L if (v,y) in F.tr))
    kap={}
    for beta,L in banks.items():
        l,fam=find_codes(len(L),r,rng)
        for v,code in zip(L,fam): kap[v]=frozenset((beta,i) for i in code)
    allcol=set().union(*F.col.values())
    col={'J':allcol}; tr={}
    for y in F.Y: tr[('J',y)]={'J'}
    bits=set().union(*kap.values())
    for (beta,i) in bits:
        col[(beta,i)]=beta
        for y in F.Y:
            D=[v for v in banks[beta] if (v,y) in F.tr]
            O=[v for v in D if (beta,i) in kap[v]]
            if not O: tr[((beta,i),y)]={'J'}
            elif len(O)==1:
                (v2,)=tuple(F.tr[(O[0],y)]); tr[((beta,i),y)]=set(kap[v2])
    return Filt(kap[v0],tr,col,Y=F.Y),kap,r
