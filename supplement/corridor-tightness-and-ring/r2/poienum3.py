# Full enumeration (no pruning) of type down-sets; exact min of max(TB,B,HB); also brute-force TB via sets for n<=7.
import sys
from math import comb
from itertools import combinations
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def downsets(n):
    H=[-1]*n
    def rec(b):
        if b==n: yield list(H); return
        if b==0: hs=range(0,n)
        elif b==1: hs=range(-1,min(n-2,max(H[0],0))+1)
        else: hs=range(-1,min(n-1-b,H[b-1])+1) if H[b-1]>=0 else [-1]
        for h in hs:
            H[b]=h; yield from rec(b+1)
        H[b]=-1
    yield from rec(0)
def types(n,H): return {(b,a) for b in range(n) for a in range(1 if b==0 else 0,H[b]+1)}
def bounds(n,Ty):
    p=[0]*(n+1)
    for (b,a) in Ty: p[b+a]+=1
    def term(k):
        pk=p[k] if k<n else 0; w=1 if k==1 else max(1,p[k-1]); return w*C(n-pk,k-pk)
    TB=sum(term(k) for k in range(1,n+1))
    B=max(p[k-1]*comb(n,k) for k in range(2,n+1))
    HB=max(sum(term(j) for j in range(1,k))+max(1,p[k-1])*comb(n,k) for k in range(2,n+1))
    return TB,B,HB,p
def brute_TB(n,Ty,p):
    # sum over sets T all of whose gaps r with (r,|T|-r) in Ty are empty, of max(1,p_{|T|-1}) (|T|>=2), 1 for |T|=1 if forced
    tot=0
    for k in range(1,n+1):
        for T in combinations(range(n),k):
            ok=True
            for r in range(k+1):
                if (r,k-r) in Ty:
                    lo=T[r-1] if r>0 else -1; hi=T[r] if r<k else n
                    if hi-lo>1: ok=False;break
            if ok: tot+= 1 if k==1 else max(1,p[k-1])
    return tot
for n in range(2,int(sys.argv[1])+1):
    cnt=0; best=None; mism=0
    for H in downsets(n):
        cnt+=1; Ty=types(n,H); TB,B,HB,p=bounds(n,Ty); v=max(TB,B,HB)
        if n<=7 and brute_TB(n,Ty,p)!=TB: mism+=1
        if best is None or v<best[0]: best=(v,H)
    print(f"n={n} downsets={cnt} min max(TB,B,HB)={best[0]} 2^(n-1)={2**(n-1)} {'OK' if best[0]==2**(n-1) else 'DIFF'} TBbrute_mismatches={mism if n<=7 else 'n/a'}",flush=True)
