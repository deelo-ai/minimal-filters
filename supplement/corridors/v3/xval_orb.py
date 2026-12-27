# cross-validate orbsat (rotation-orbit encoding) against mu.minimum (plain encoding)
import random, sys
from mu import *
import orbsat; orbsat.VERB=False
seed=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(seed)
mism=0; hist={}
for t in range(trials):
    n=random.choice([3,4,4,5])
    rot=pinj([(i+1)%n for i in range(n)])
    L=[rot]
    for _ in range(random.randint(1,2)):
        p=list(range(n)); random.shuffle(p)
        L.append(pinj([p[i] if random.random()<0.75 else -1 for i in range(n)]))
    cols=[random.choice([1,2,3,4,5,6,7]) for _ in range(n)]
    V0=(1<<n)-1
    # guard: skip instances whose clique enumeration would explode
    R=reach(n,L,V0); bad=incompat(n,L,cols,R)
    nonadj=sum(1 for i in range(len(R)) for j in range(i+1,len(R)) if (R[i],R[j]) not in bad)
    if len(R)>20 and nonadj>3*len(R): continue
    m,_,_=minimum(n,L,V0,cols,lo=1)
    # orbit solver: find min by scanning
    k=1
    while not orbsat.run(n,L,cols,k)[0]: k+=1
    hist[m]=hist.get(m,0)+1
    if k!=m: mism+=1; print('MISMATCH',n,m,k)
print('mismatches',mism,'hist',sorted(hist.items()))
