import itertools, random
def fam(terms, r):
    K=len(terms); occ=[(j,l) for j,T in enumerate(terms) for l in sorted(T)]  # l=(var,sign)
    occ.sort(key=lambda o:o[1][0]); m=K+len(occ); F=set()
    for j in range(K):
        p=['1' if t==j else '0' for t in range(K)]+['1' if o[0]==j else '0' for o in occ]; F.add(''.join(p))
    for y in itertools.product([0,1],repeat=r):
        p=['*']*K+[('*' if y[l[0]]==l[1] else '0') for (j,l) in occ]; F.add(''.join(p))
    return sorted(F), m
def hits(s,p): return all(c=='*' or c==x for c,x in zip(p,s))
def h(F,m,cap):
    pts=[''.join(t) for t in itertools.product('01',repeat=m)]
    # restrict to points hitting a total pattern or useful: brute force all
    for k in range(1,cap+1):
        for S in itertools.combinations(pts,k):
            if all(any(hits(s,p) for s in S) for p in F): return k
    return None
rng=random.Random(3); n=0
for it in range(400):
    r=rng.randint(1,2); K=rng.randint(1,3)
    terms=[frozenset((v,rng.randint(0,1)) for v in rng.sample(range(r),rng.randint(1,r))) for _ in range(K)]
    F,m=fam(terms,r)
    if m>7: continue
    taut=all(any(all(y[v]==s for v,s in T) for T in terms) for y in itertools.product([0,1],repeat=r))
    hv=h(F,m,K+1); hv = hv if hv is not None else K+2
    assert hv>=K and ((hv==K)==taut),(terms,F,hv,taut); n+=1
print('own check of Lemma 3.1 gadget on',n,'DNFs: h>=K, h==K iff tautology')
