import sys, random, time
from r1 import *
l=int(sys.argv[1]); T=int(sys.argv[2]); seed0=int(sys.argv[3]); N=int(sys.argv[4]); pF=float(sys.argv[5])
stats={}
for sd in range(seed0, seed0+N):
    rng=random.Random(sd)
    nR=rng.choice([1,2,3])
    A,r0,Forb,Bad=rand_inst(rng,l,T,nR,pF,0.15)
    F,K,k,R=build(l,T,A,r0,Forb,Bad)
    ok,_=check_sso(F); assert ok
    for w in K: assert reach(F,w), w
    if sd%3==0:
        Ks=[reach(F,w) for w in K]
        for i in range(len(Ks)):
            for j in range(i+1,len(Ks)):
                assert conflict(F,Ks[i],Ks[j]),(K[i],K[j])
    sol=hct_solve(l,T,A,r0,Forb,Bad)
    t0=time.time()
    r=sat_k(F,k,K)
    fam=None
    if sol is not None:
        fam=family_check(F,l,T,A,r0,sol,R)
        assert fam[0], fam
    agree = (r == (sol is not None))
    print(sd, 'nR',nR,'|V|',len(F.col),'k',k,'HCT',sol is not None,'SAT',r,'family',fam and fam[:2],'agree',agree, '%.1fs'%(time.time()-t0), flush=True)
    stats[(sol is not None, agree)]=stats.get((sol is not None,agree),0)+1
print(stats)
