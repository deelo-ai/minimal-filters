import itertools, random
def fam(terms, r):
    K=len(terms); occ=sorted([(v,j,s) for j,t in enumerate(terms) for (v,s) in t])  # ordered by variable
    m=K+len(occ); F=set()
    for j in range(K):
        F.add(tuple(1 if i==j else 0 for i in range(K))+tuple(1 if jj==j else 0 for (v,jj,s) in occ))
    for y in itertools.product((0,1),repeat=r):
        F.add(tuple(['*']*K)+tuple('*' if y[v]==s else 0 for (v,jj,s) in occ))
    return m,F
def h(m,F):
    pts=list(itertools.product((0,1),repeat=m)); F=list(F)
    hits={p:frozenset(i for i,f in enumerate(F) if all(a=='*' or a==b for a,b in zip(f,p))) for p in pts}
    full=frozenset(range(len(F)))
    for k in range(len(F)+1):
        for S in itertools.combinations(pts,k):
            if frozenset().union(*[hits[p] for p in S])==full: return k
rng=random.Random(5); n=0
while n<120:
    r=rng.randint(1,3); K=rng.randint(1,3)
    terms=[]
    for j in range(K):
        vs=rng.sample(range(r),rng.randint(1,min(2,r))); terms.append([(v,rng.randint(0,1)) for v in vs])
    m,F=fam(terms,r)
    if m>9: continue
    taut=all(any(all(y[v]==s for v,s in t) for t in terms) for y in itertools.product((0,1),repeat=r))
    hv=h(m,F); assert hv>=K and ((hv==K)==taut),(terms,hv); n+=1
print('taut gadget ok on',n)
