import sys, random, time, itertools
from myspec import *
seed,nT,n,reps=map(int,sys.argv[1:5]); random.seed(seed)
T=list(range(1,nT+1)); pairs=[(a,b) for a in T for b in T]
agree=0
for r in range(reps):
    p=random.choice([0.35,0.5,0.65])
    H={q for q in pairs if random.random()<p}; Vr={q for q in pairs if random.random()<p}; t0=random.choice(T)
    S=spec(T,H,Vr,t0,n)
    N=2*n; m=nT; k=(2**(N+1)-1)+2**N*(5*m+4)+(5*m+10)
    # my own fooling set: greedy over ALL strings of L, shortest first (independent of their K)
    cand=sorted(S,key=lambda s:(len(s),str(s)))
    K=fooling_greedy(S,cand)
    t=time.time()
    if len(K)>k: print("FOOLING SET LARGER THAN k!",len(K),k); 
    sat=sat_min(S,k,K[:k] if len(K)<=k else None)
    til=tileable(T,H,Vr,t0,n)
    ok=(sat==til); agree+=ok
    print(r,"H",sorted(H),"V",sorted(Vr),"t0",t0,"|K|greedy",len(K),"k",k,"tileable",til,"SAT",sat,"agree",ok,"%.1fs"%(time.time()-t),flush=True)
print("agree",agree,"/",reps)
