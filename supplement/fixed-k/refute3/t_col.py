import sys,random,time,itertools
from core import *; from cons import *
rng=random.Random(int(sys.argv[1])); bad=0; t0=time.time(); dist={}
for it in range(int(sys.argv[2])):
    n=rng.randint(2,7); p=rng.random()
    E=[(u,w) if rng.random()<.5 else (w,u) for u,w in itertools.combinations(range(n),2) if rng.random()<p]
    if not E: continue
    x=chi(n,E); F=colfilter(n,E); G=colfilter(n,E,so=True)
    a=minsat(F); b=minsat(G)
    dist[x]=dist.get(x,0)+1
    if a!=x or b!=x+1: bad+=1; print("FAIL",n,E,x,a,b)
print("col bad",bad,dist,"%.1fs"%(time.time()-t0))
