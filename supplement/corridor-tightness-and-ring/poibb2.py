# Branch-and-bound search for type down-sets with max(TB,B) < 2^(n-1)  (POI_n counting bound).
# Columns b=0..n-1 with heights H[b]; column 0 holds (0,a), 1<=a<=H0; column b>=1 holds (b,a), 0<=a<=H[b].
# After columns 0..b are fixed, p_k is final for k<=b, so TB terms for levels k<=b and B terms with k-1<=b are final.
import sys
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def search(n, limit_report=5):
    target=2**(n-1)
    found=[]; nodes=0
    p=[0]*(n+1)
    H=[-1]*n
    def addcol(b,h,sgn):
        lo=1 if b==0 else 0
        for a in range(lo,h+1): p[b+a]+=sgn
    def term(k):  # TB term for level k (needs p[k-1], p[k] final)
        pk=p[k] if k<n else 0
        w=1 if k==1 else max(1,p[k-1])
        return w*C(n-pk,k-pk)
    def rec(b,tb,bb):
        nonlocal nodes
        nodes+=1
        # levels <= b-1 are final and included in tb; B terms with k-1<=b-1 included in bb
        if tb>=target or bb>=target: return
        if b==n:
            tbf=tb+term(n)
            bbf=max(bb,tb+max(1,p[n-1]))
            if max(tbf,bbf)<target and len(found)<limit_report: found.append((max(tbf,bbf),list(H),p[1:n]))
            return
        if b==0: hs=range(0,n)
        elif b==1: hs=range(-1,min(n-2,max(H[0],0))+1)
        else: hs=range(-1,min(n-1-b,H[b-1])+1) if H[b-1]>=0 else [-1]
        for h in hs:
            H[b]=h
            if h>=0: addcol(b,h,1)
            # now level b is final (columns 0..b fixed)
            tb2=tb+(term(b) if b>=1 else 0)
            bb2=max(bb,tb+max(1,p[b])*comb(n,b+1)) if b>=1 else bb
            rec(b+1,tb2,bb2)
            if h>=0: addcol(b,h,-1)
        H[b]=-1
    rec(0,0,0)
    return found,nodes,target
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    f,nodes,t=search(n)
    print(f"n={n}: search nodes={nodes}  down-sets with max(TB,B)<2^(n-1): {len(f)}  {f[:2]}",flush=True)
