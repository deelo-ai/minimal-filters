import random, sys, time
from myred import *
from rawsolve import raw_le
seed,reps,mode,maxst=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4])
rng=random.Random(seed); gam=['a','b']; stats={}
for r in range(reps):
    while True:
        m=rng.choice([1,2,2,3]); Bs=[rand_dfa(rng.choice([1,2]),gam,rng,rng.choice([.3,.5,.7])) for _ in range(m)]
        if sum(B['n'] for B in Bs)<=maxst: break
    if mode=='pad': Bp=[padded(B,gam) for B in Bs]; sig=gam+['e']
    else: Bp=[unpadded(B) for B in Bs]; sig=gam
    u=univ(Bp,sig); F,k=build(Bp,sig); t=time.time()
    a,_=raw_le(F,k); b,_=raw_le(F,k-1)
    key=(u,a,b); stats[key]=stats.get(key,0)+1
    print(r,'m',m,'k',k,'univ',u,'min<=k',a,'min<=k-1',b,'%.1fs'%(time.time()-t),flush=True)
print('SUMMARY (univ,min<=k,min<=k-1)',stats)
