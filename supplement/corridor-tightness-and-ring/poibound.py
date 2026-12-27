# For POI_n: lower bound  |M| >= sum_{T in FT(Ty)} max(1, p_{|T|-1}(Ty))  for every down-set Ty of types.
# Enumerate all down-sets Ty of {(b,a): b,a>=0, 1<=b+a<=n-1} (componentwise order) and report min bound.
import sys
from functools import lru_cache
def downsets(n):
    pts=[(b,a) for b in range(n) for a in range(n) if 1<=b+a<=n-1]
    # columns b=0..n-1; column b holds a in [lo_b, A(b)], lo_0=1, lo_b=0
    res=[]
    def rec(b,prevA,cur):
        if b==n:
            res.append(frozenset(cur)); return
        lo=1 if b==0 else 0
        maxA=n-1-b
        if b>0: maxA=min(maxA,prevA if prevA>=0 else -1)
        # A(b) can be lo-1 (empty column) .. maxA ; down-closure: (b,a) in => (b-1,a) in (handled by A nonincreasing, except b=1->0 with a=0)
        for A in range(lo-1,maxA+1):
            col=[(b,a) for a in range(lo,A+1)]
            if b>0 and A<0:
                # empty column: all later columns empty
                res.append(frozenset(cur)); return_flag=True
                continue
            rec(b+1,A,cur+col)
    # handle b=0 specially: A(0) in {0(empty),1..n-1}
    for A0 in range(0,n):
        col=[(0,a) for a in range(1,A0+1)]
        # column 1 must satisfy: (1,a) for a>=1 requires (0,a): A(1) <= max(A0,0) ; (1,0) always allowed
        def rec2(b,prevA,cur):
            if b==n: res.append(frozenset(cur)); return
            maxA=n-1-b
            maxA=min(maxA, prevA)
            res_empty=False
            for A in range(-1,maxA+1):
                if A<0:
                    res.append(frozenset(cur)); continue
                rec2(b+1,A,cur+[(b,a) for a in range(0,A+1)])
        rec2(1, A0 if A0>=1 else 0 if True else 0, col)
    return set(res)
def bound(n,Ty):
    pc=lambda S:bin(S).count('1')
    p=[0]*(n+1)
    for (b,a) in Ty: p[b+a]+=1
    tot=0
    for S in range(1,1<<n):
        el=[i for i in range(n) if S>>i&1]; k=len(el)
        # gaps: r = number of elements of S below the gap
        nontop=False
        for r in range(k+1):
            if (r,k-r) in Ty:
                lo=el[r-1]+1 if r>0 else 0
                hi=el[r]-1 if r<k else n-1
                if hi>=lo: nontop=True; break
        if not nontop:
            tot+=max(1,p[k-1]) if k>=2 else 1
    return tot
for n in range(2,int(sys.argv[1])+1):
    Ds=downsets(n)
    best=min((bound(n,T),sorted(T)) for T in Ds)
    print(n,"#downsets",len(Ds),"min bound",best[0],"2^(n-1)",2**(n-1),"argmin",best[1] if n<=6 else '')

def bound2(n,Ty):
    from math import comb
    p=[0]*(n+1)
    for (b,a) in Ty: p[b+a]+=1
    B=max([p[k-1]*comb(n,k) for k in range(2,n+1)]+[n])
    return max(bound(n,Ty),B)
if __name__=='__main__' and len(sys.argv)>2:
    for n in range(2,int(sys.argv[2])+1):
        Ds=downsets(n)
        res=sorted((bound2(n,T),sorted(T)) for T in Ds)
        bad=[r for r in res if r[0]<2**(n-1)]
        print(n,"min combined bound",res[0][0],"2^(n-1)",2**(n-1),"#downsets below target",len(bad), bad[:3] if n<=6 else '')
