import random,sys,time
from mu import *
from mon import *
from fam import two,idc
seed=int(sys.argv[1]); n=int(sys.argv[2]); trials=int(sys.argv[3]); req=sys.argv[4]
random.seed(seed)
cnt=0;res={}
while cnt<trials:
    k=random.choice([2,3])
    gens=[]
    for _ in range(k):
        p=list(range(n)); random.shuffle(p)
        f=[p[i] if random.random()<0.8 else -1 for i in range(n)]
        gens.append(tuple(f))
    M=closure(gens,n)
    if req=='r2' and not has_all_rank2(M,n): continue
    L=[pinj(g) for g in gens]
    R=reach(n,L,(1<<n)-1)
    if len(R)<2**n-1: continue
    cnt+=1
    mi,_,_=minimum(n,L,(1<<n)-1,idc(n),lo=1)
    ms=[minimum(n,L,(1<<n)-1,[1<<(i==r) for i in range(n)],lo=1)[0] for r in range(n)]
    units=sum(1 for f in M if rank(f)==n)
    key=(mi,tuple(ms))
    res.setdefault(key,[]); res[key].append((len(M),units))
for k,v in sorted(res.items()): print(k,len(v),sorted(set(v)))
