# cross-validate the claimant's famsat2.run against my independent state-assignment solver
import sys, random, time
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '../v2'))
import famsat2
from stateassign import solve
seed=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(seed)
mism=0; hist={}
for it in range(N):
    n=random.randint(2,4); Y=random.randint(1,3); nc=random.randint(2,3)
    Ls=[[set(v for v in range(n) if random.random()<random.choice([0.2,0.35,0.5])) for _ in range(n)] for _ in range(Y)]
    if random.random()<0.5: # make deterministic partial
        Ls=[[ (set([random.randrange(n)]) if random.random()<0.8 else set()) for _ in range(n)] for _ in range(Y)]
    V0=set(v for v in range(n) if random.random()<0.5) or {0}
    c=[set(cc for cc in range(nc) if random.random()<0.4) or {random.randrange(nc)} for _ in range(n)]
    F=(n,Ls,V0,c)
    k=1
    while not solve(F,k)[0]: k+=1
    trans=[[sum(1<<w for w in L[v]) for v in range(n)] for L in Ls]
    init=sum(1<<v for v in V0); col=[sum(1<<cc for cc in c[v]) for v in range(n)]
    def fam(k):
        r=famsat2.run(trans,init,col,k)
        return r[3]
    ok = fam(k) and (k==1 or not fam(k-1))
    hist[k]=hist.get(k,0)+1
    if not ok: mism+=1; print('MISMATCH',F,k)
print('seed',seed,'N',N,'mismatches',mism,'hist',sorted(hist.items()))
