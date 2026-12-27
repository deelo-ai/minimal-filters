# DP over p-sequences (necessary constraints only): minimise TB subject to B < 2^(n-1).
# p_j = number of types at level j (1<=j<=n-1); constraints: 0<=p_j<=j+1, p_1<=2, p_{j+1}<=p_j+1, p_j=0 => p_{j+1}=0.
# TB = sum_{k=1}^{n} w_k * C(n-g_k, k-g_k), g_k=p_k (k<n), g_n=0, w_1=1, w_k=max(1,p_{k-1})
# B  = max_{k=2..n} p_{k-1}*C(n,k)
import sys
from math import comb
def C(a,b):
    if b<0 or a<0: return 1 if (a==-1 and b==-1) else 0
    return comb(a,b)
def minTB(n):
    target=2**(n-1)
    cap=[None]*(n+1)
    for k in range(2,n+1):
        # p_{k-1} * C(n,k) < target
        cap[k-1]=(target-1)//comb(n,k)
    INF=float('inf')
    # state after choosing p_k: dp[p_k] = min partial TB over terms 1..k
    dp={}
    for p1 in range(0,min(2,cap[1])+1):
        dp[p1]=C(n-p1,1-p1)*1
    for k in range(2,n):
        nd={}
        for pprev,val in dp.items():
            for pk in range(0,min(k+1,pprev+1,cap[k])+1):
                if pprev==0 and pk>0: continue
                w=max(1,pprev)
                v=val+w*C(n-pk,k-pk)
                if v<nd.get(pk,INF): nd[pk]=v
        dp=nd
    best=INF; arg=None
    for pprev,val in dp.items():
        v=val+max(1,pprev)*1  # k=n term: C(n,n)=1
        if v<best: best=v
    return best,target
for n in range(2,int(sys.argv[1])+1):
    b,t=minTB(n)
    print(n, "min TB subject to B<2^(n-1):", b, "target", t, "OK" if (b==float('inf') or b>=t) else "FAIL")
