# thm:B check on random acyclic SSO filters (2 colours), larger than ufa-indep's
import sys,random,time
from collections import defaultdict
from fn import explore
from binr import Bin
from sepsat import apta, suffix_maps, greedy_clique, solve
def fmin(res,col):
    lab0=[(w,{('o1' if any(col[v]==1 for v in c) else 'o0'):1}) for w,c in res]
    nodes,lab,par,alph=apta(lab0)
    sm=suffix_maps(nodes,lab); cq=greedy_clique(sm,1500)
    k=max(1,len(cq))
    while not solve(nodes,lab,par,alph,k,cq): k+=1
    return k,len(nodes)
seed=int(sys.argv[1]); N=int(sys.argv[2]); nv=int(sys.argv[3]); ny=int(sys.argv[4])
rng=random.Random(seed); done=0; tries=0
while done<N and tries<100000:
    tries+=1
    Y=['y%d'%i for i in range(ny)]
    order=list(range(nv))
    E=defaultdict(set)
    for u in range(nv):
        for y in Y:
            for v in range(u+1,nv):
                if rng.random()<float(sys.argv[6]): E[(u,y)].add(v)
    col={v:rng.randint(0,1) for v in range(nv)}
    V0={0} if rng.random()<0.7 else {0,1}
    res,out=explore(V0,E)
    if any(len({col[v] for v in c})>1 for w,c in res): continue
    if len(res)<4: continue
    if not any((u,y) in E for u in range(nv) for y in Y): continue
    used=sorted({y for (u,y) in E if E[(u,y)]})
    if len(used)<ny: continue
    t0=time.time()
    mg,ng=fmin(res,col)
    if mg<int(sys.argv[5]): continue
    B0,EB,cB,mB=Bin(V0,E,col)
    resB,_=explore(B0,EB)
    mb,nb=fmin(resB,cB)
    ok = mb==(ny+1)*mg+1
    print('nv',nv,'Y',ny,'min(G)',mg,'min(Bin)',mb,'pred',(ny+1)*mg+1,'aptaB',nb,'OK' if ok else 'FAIL',round(time.time()-t0,1),flush=True)
    done+=1
