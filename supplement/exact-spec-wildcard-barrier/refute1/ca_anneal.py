# Own simulated annealing for binary covering arrays CA(N; t, k): find N x k 0/1 matrix covering
# every t-set of columns with all 2^t patterns. Usage: python3 ca_anneal.py N t k seed iters
import sys, random, itertools, math
N,t,k,seed,iters=map(int,sys.argv[1:6]); random.seed(seed)
S=list(itertools.combinations(range(k),t)); idx={}
for si,s in enumerate(S):
    for c in s: idx.setdefault(c,[]).append(si)
M=[[random.randint(0,1) for _ in range(k)] for _ in range(N)]
cnt=[[0]*(1<<t) for _ in S]
def pat(r,s): 
    v=0
    for c in s: v=2*v+M[r][c]
    return v
for si,s in enumerate(S):
    for r in range(N): cnt[si][pat(r,s)]+=1
unc=sum(1 for si in range(len(S)) for p in range(1<<t) if cnt[si][p]==0)
T=1.0
for it in range(iters):
    if unc==0: break
    if it%200000==0: print("it",it,"unc",unc,flush=True)
    r=random.randrange(N); c=random.randrange(k)
    d=0; ch=[]
    for si in idx[c]:
        s=S[si]; p0=pat(r,s); M[r][c]^=1; p1=pat(r,s); M[r][c]^=1
        ch.append((si,p0,p1))
    for si,p0,p1 in ch:
        if cnt[si][p0]==1: d+=1
        if cnt[si][p1]==0: d-=1
    if d<=0 or random.random()<math.exp(-d/T):
        M[r][c]^=1
        for si,p0,p1 in ch:
            cnt[si][p0]-=1; cnt[si][p1]+=1
        unc+=d
    T=max(0.05,T*0.99999)
print("N",N,"t",t,"k",k,"uncovered",unc)
if unc==0:
    # independent verification
    ok=all(len({tuple(M[r][c] for c in s) for r in range(N)})==(1<<t) for s in S)
    print("verified",ok); print("\n".join("".join(map(str,row)) for row in M))
