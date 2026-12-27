# Enumerate all type down-sets for POI_n via column heights; evaluate the counting bound by closed formulas.
#   TB = sum_{k=1}^{n} max(1,p_{k-1}) * C(n-p_k, k-p_k)   (p_0 := 0, p_n := 0, C(-1,-1):=1 is never needed)
#   B  = max_{k=2..n} p_{k-1} C(n,k)
import sys
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def run(n, check_brute=False):
    target=2**(n-1); cnt=0; worst=None
    pcount=[0]*(n+1)
    def evaluate():
        p=[0]*(n+1)
        for b in range(n):
            h=H[b]
            lo=1 if b==0 else 0
            for a in range(lo,h+1): p[b+a]+=1
        TB=0
        for k in range(1,n+1):
            pk=p[k] if k<n else 0
            w=1 if k==1 else max(1,p[k-1])
            TB+=w*C(n-pk,k-pk)
        B=max(p[k-1]*comb(n,k) for k in range(2,n+1))
        return max(TB,B),p
    H=[-1]*n
    res=[]
    def rec(b):
        nonlocal cnt,worst
        if b==n:
            cnt+=1; v,p=evaluate()
            if worst is None or v<worst[0]: worst=(v,list(H),p[1:n])
            return
        if b==0: hs=range(0,n)            # column 0: a in [1..H0], H0=0 means empty
        elif b==1: hs=range(-1,min(n-2,max(H[0],0))+1)
        else: hs=range(-1,min(n-1-b,H[b-1])+1) if H[b-1]>=0 else [-1]
        for h in hs:
            H[b]=h; rec(b+1)
        H[b]=-1
    rec(0)
    return cnt,worst,target
for n in range(2,int(sys.argv[1])+1):
    cnt,w,t=run(n)
    print(f"n={n}: down-sets enumerated={cnt}  min max(TB,B)={w[0]}  target 2^(n-1)={t}  {'OK' if w[0]>=t else 'FAIL'}  argmin heights={w[1]} p={w[2]}",flush=True)
