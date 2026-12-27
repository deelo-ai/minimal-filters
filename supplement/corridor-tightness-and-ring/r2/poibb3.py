# Branch-and-bound over type down-sets for POI_n (round 2).
# mode "TB,B"   : bound = max(TB,B)              (the round-1 bound; now counts ALL bad leaves and the exact min)
# mode "TB,B,HB": bound = max(TB,B,HB) with the hybrid bound
#     HB = max_k [ sum_{j<k} w_j C(n-p_j, j-p_j) + max(1,p_{k-1}) C(n,k) ]
# Prefix quantities only grow along the search, so pruning at >= target is sound for counting "bad" leaves.
# Exact min is tracked over leaves reached (pruned branches have value >= target, so min<target is exact).
import sys
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def search(n, hyb):
    target=2**(n-1)
    st={'nodes':0,'bad':0,'min':None,'ex':None}
    p=[0]*(n+1); H=[-1]*n
    def addcol(b,h,sgn):
        for a in range(1 if b==0 else 0,h+1): p[b+a]+=sgn
    def term(k):
        pk=p[k] if k<n else 0
        w=1 if k==1 else max(1,p[k-1])
        return w*C(n-pk,k-pk)
    def rec(b,tb,bb):
        st['nodes']+=1
        if tb>=target or bb>=target: return
        if b==n:
            tbf=tb+term(n)
            v=max(tbf,bb,p[n-1])
            if v<target:
                st['bad']+=1
                if st['min'] is None or v<st['min']: st['min']=v; st['ex']=(list(H),p[1:n])
            return
        if b==0: hs=range(0,n)
        elif b==1: hs=range(-1,min(n-2,max(H[0],0))+1)
        else: hs=range(-1,min(n-1-b,H[b-1])+1) if H[b-1]>=0 else [-1]
        for h in hs:
            H[b]=h
            if h>=0: addcol(b,h,1)
            if b>=1:
                tb2=tb+term(b)
                bb2=max(bb,p[b]*comb(n,b+1))
                if hyb: bb2=max(bb2, tb2+max(1,p[b])*comb(n,b+1))
            else: tb2,bb2=tb,bb
            rec(b+1,tb2,bb2)
            if h>=0: addcol(b,h,-1)
        H[b]=-1
    rec(0,0,0)
    return st,target
hyb = sys.argv[3]=="hyb"
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    st,t=search(n,hyb)
    print(f"n={n} mode={'TB,B,HB' if hyb else 'TB,B'} nodes={st['nodes']} bad={st['bad']} min={st['min'] if st['min'] is not None else '>=target'} target={t} ex={st['ex']}",flush=True)
