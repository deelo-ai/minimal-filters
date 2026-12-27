# Independent from-scratch check of Construction 3.1 / Lemmas 3.3-3.5 of approx_2exp.md.
# Small random projection games; hypergraph edges built literally from the definition (all
# subsets E of N(a) with 2<=|E|<=2M); independence of ALL vertex subsets by bitmask (numpy).
import itertools, math, random, sys
import numpy as np
seed=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(seed)
stats=dict(trials=0,val1=0,c34=0,c35=0,c35app=0,c33=0,tight=1e9)
for tr in range(trials):
    M=random.choice([2,3]); m=random.choice([2,3]); nA=random.choice([1,2]); nB=2
    SA=range(M); SB=range(m)
    plant=random.random()<0.5
    fA=[random.randrange(M) for _ in range(nA)]; fB=[random.randrange(m) for _ in range(nB)]
    edges=[]
    for _ in range(random.randint(2,5)):
        a=random.randrange(nA); b=random.randrange(nB)
        pi=[random.randrange(m) for _ in SA]
        if plant: pi[fA[a]]=fB[b]
        edges.append((a,b,tuple(pi)))
    Acc=[]
    for a in range(nA):
        s=set(x for x in SA if random.random()<0.6)
        if plant: s.add(fA[a])
        Acc.append(s)
    # value by enumeration
    best=0
    for gA in itertools.product(SA,repeat=nA):
        for gB in itertools.product(SB,repeat=nB):
            v=sum(1 for (a,b,pi) in edges if gA[a] in Acc[a] and pi[gA[a]]==gB[b])/len(edges)
            best=max(best,v)
    val=best
    Z=list(itertools.product([0,1],repeat=m)); V=[(b,z) for b in range(nB) for z in Z]
    idx={v:i for i,v in enumerate(V)}; nV=len(V)
    hedges=[]
    for a in range(nA):
        obs=[(e,b) for e,(aa,b,pi) in enumerate(edges) if aa==a]
        if not obs: continue
        Na=[v for v in V if any(v[0]==b for _,b in obs)]
        for s in range(2,2*M+1):
            for E in itertools.combinations(Na,s):
                Es=set(E); ok=True
                for x in Acc[a]:
                    vals=set(z[edges[e][2][x]] for (e,b) in obs for (bb,z) in Es if bb==b)
                    if len(vals)<2: ok=False;break
                if ok: hedges.append(sum(1<<idx[v] for v in E))
    subs=np.arange(1<<nV,dtype=np.int64); indep=np.ones(1<<nV,dtype=bool)
    for em in hedges: indep &= (subs & em)!=em
    # Lemma 3.3 criterion on random subsets
    for _ in range(300):
        S=random.randrange(1<<nV); I=[V[i] for i in range(nV) if S>>i&1]
        crit=True
        for a in range(nA):
            obs=[(e,b) for e,(aa,b,pi) in enumerate(edges) if aa==a]
            inN=[v for v in I if any(v[0]==b for _,b in obs)]
            if len(inN)<2: continue
            if not any(len(set(z[edges[e][2][x]] for (e,b) in obs for (bb,z) in I if bb==b))<=1 for x in Acc[a]): crit=False
        assert crit==bool(indep[S]),("L3.3 fail",tr)
        stats['c33']+=1
    # Lemma 3.4
    if val==1:
        stats['val1']+=1
        # find winning strategy, colour by dictator; check both classes independent
        for gA in itertools.product(SA,repeat=nA):
          for gB in itertools.product(SB,repeat=nB):
            if all(gA[a] in Acc[a] and pi[gA[a]]==gB[b] for (a,b,pi) in edges):
                c0=sum(1<<idx[(b,z)] for (b,z) in V if z[gB[b]]==0); c1=((1<<nV)-1)^c0
                assert indep[c0] and indep[c1],("L3.4 fail",tr); stats['c34']+=1; break
          else: continue
          break
    # Lemma 3.5 over all independent sets
    pb=[sum(1 for e in edges if e[1]==b)/len(edges) for b in range(nB)]
    wv=np.array([pb[b]/2**m for (b,z) in V])
    bits=((subs[:,None]>>np.arange(nV))&1).astype(float)
    w=bits@wv; w=w[indep]
    wmax=w.max()
    for eps in sorted(set(np.round(w,12))):
        if eps<=0 or 2**m<4/eps: continue
        stats['c35app']+=1
        bound=eps/(2*math.log2(2/eps))
        assert val>=bound-1e-12,("L3.5 fail",tr,eps,val,bound)
        stats['tight']=min(stats['tight'],val/bound)
    stats['c35']+=1; stats['trials']+=1
print("OK",stats)
