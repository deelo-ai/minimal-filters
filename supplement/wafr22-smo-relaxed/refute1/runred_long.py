# targeted: NO instances with shortest witness >= L, and YES instances where no single DFA universal
import random, sys, time
from myred import *
from rawsolve import raw_le
def shortest_wit(Bs,sig):
    st=tuple(B['init'] for B in Bs); dist={st:0}; Q=[st]
    while Q:
        t=Q.pop(0)
        if not any(t[i] in Bs[i]['fin'] for i in range(len(Bs))): return dist[t]
        for a in sig:
            t2=tuple(Bs[i]['d'][(t[i],a)] for i in range(len(Bs)))
            if t2 not in dist: dist[t2]=dist[t]+1; Q.append(t2)
    return None
seed,reps,mode,L=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4])
rng=random.Random(seed); gam=['a','b']; stats={}
for r in range(reps):
    while True:
        Bs=[rand_dfa(rng.choice([2,3]),gam,rng,0.6) for _ in range(2)]
        if sum(B['n'] for B in Bs)>5: continue
        U=[unpadded(B) for B in Bs]; w=shortest_wit(U,gam)
        if mode=='no' and w is not None and w>=L: break
        if mode=='yes' and w is None and all(shortest_wit([u],gam) is not None for u in U): break
    Bp=[padded(B,gam) for B in Bs]; sig=gam+['e']
    u=univ(Bp,sig); F,k=build(Bp,sig); t=time.time()
    a,_=raw_le(F,k); b,_=raw_le(F,k-1)
    key=(u,a,b); stats[key]=stats.get(key,0)+1
    print(r,'k',k,'wit',w,'univ',u,'min<=k',a,'min<=k-1',b,'%.1fs'%(time.time()-t),flush=True)
print('SUMMARY (univ,min<=k,min<=k-1)',stats)
