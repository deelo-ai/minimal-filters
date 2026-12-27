# Independent brute-force check of Construction 3.1 / Lemmas 3.3-3.5 of approx_2exp.md
import itertools, random, math, sys
from fractions import Fraction
def val(G):
    nA,nB,M,m,E,acc=G
    best=Fraction(0)
    for fA in itertools.product(range(M),repeat=nA):
        for fB in itertools.product(range(m),repeat=nB):
            w=sum(1 for (a,b,pi) in E if fA[a] in acc[a] and pi[fA[a]]==fB[b])
            best=max(best,Fraction(w,len(E)))
    return best
def run(seed,trials,mm):
    rng=random.Random(seed); worst=None; stats=[0,0,0]
    for t in range(trials):
        M=rng.choice([1,2,3]); m=mm; nB=(1 if mm>=4 else rng.choice([1,2])); nA=rng.choice([1,2,3]); nE=rng.choice([2,3,4,5,6])
        planted=rng.random()<0.4
        fA=[rng.randrange(M) for _ in range(nA)]; fB=[rng.randrange(m) for _ in range(nB)]
        E=[]
        for _ in range(nE):
            a=rng.randrange(nA); b=rng.randrange(nB); pi=[rng.randrange(m) for _ in range(M)]
            if planted: pi[fA[a]]=fB[b]
            E.append((a,b,tuple(pi)))
        if rng.random()<0.3: E.append(E[0][:2]+(tuple(rng.randrange(m) for _ in range(M)),))  # multi-edge
        acc=[frozenset(x for x in range(M) if rng.random()<0.6 or (planted and x==fA[a])) for a in range(nA)]
        G=(nA,nB,M,m,E,acc)
        V=[(b,z) for b in range(nB) for z in itertools.product((0,1),repeat=m)]
        n=len(V)
        Na={a:[i for i,(b,z) in enumerate(V) if any(e[0]==a and e[1]==b for e in E)] for a in range(nA)}
        def isedge(a,S):
            for x in acc[a]:
                vals=set(V[i][1][pi[x]] for i in S for (aa,bb,pi) in E if aa==a and bb==V[i][0])
                if len(vals)<2: return False
            return True
        edges=set()
        for a in range(nA):
            for s in range(2,2*M+1 if 2*M>=2 else 3):
                for S in itertools.combinations(Na[a],s):
                    if isedge(a,S): edges.add(sum(1<<i for i in S))
        edges=list(edges)
        pb=[Fraction(sum(1 for e in E if e[1]==b),len(E)) for b in range(nB)]
        wv=[pb[b]/2**m for (b,z) in V]
        v=val(G)
        # max-weight independent set by brute force over all subsets
        best=Fraction(0)
        for mask in range(1<<n):
            if any(mask&e==e for e in edges): continue
            w=sum(wv[i] for i in range(n) if mask>>i&1)
            if w>best: best=w
        # chromatic number <=2 check when val==1
        if v==1:
            stats[0]+=1
            ok=False
            for col in range(1<<n):
                if all((col&e)!=e and (col&e)!=0 for e in edges): ok=True;break
            assert ok,("L3.4 FAIL",G)
        eps=best
        if eps>0 and 2**m>=4/eps:
            stats[1]+=1
            bound=eps/(2*math.log2(2/eps))
            assert v>=bound-1e-12,("L3.5 FAIL",G,v,eps)
            r=float(v)/bound
            if worst is None or r<worst[0]: worst=(r,v,eps)
        stats[2]+=1
    print("seed",seed,"m",mm,"stats(yes,L35applicable,total)",stats,"tightest val/bound",worst)
run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
