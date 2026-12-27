import random,sys,time
from mu import *
from mon import *
from fam import two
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
    m,_,_=minimum(n,L,(1<<n)-1,two(n),lo=1)
    nonperm=sum(1 for f in M if rank(f)<n)
    res.setdefault(m,0); res[m]+=1
    if m<2**n-1: print('BELOW',m,gens,'|M|=',len(M),flush=True)
print(res)
