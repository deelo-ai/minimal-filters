# Theorem R counting inequality: for 1<=h<=n-1 need max(A(h),B(h)) >= 2^n-1, where
#  A(h) = sum_{k>=h+2} C(n,k) + (h+1) C(n,h+1)      [uses c(T)>=h+1 for |T|=h+1]
#  B(h) = max_{2<=k<=h+1} k C(n,k)
# Variant 'norot' (no permutation of V available): c(W)>=|W| only for |W|<=min(h+1,n-1).
import sys
from math import comb
def table(n,norot):
    bad=[]
    for h in range(1,n):
        top=min(h+1,n-1) if norot else h+1
        if h+1<=top: A=sum(comb(n,k) for k in range(h+2,n+1))+(h+1)*comb(n,h+1)
        else: A=sum(comb(n,k) for k in range(h+1,n+1))  # only c(V)>=1
        B=max([k*comb(n,k) for k in range(2,top+1)]+[0])
        if max(A,B)<2**n-1: bad.append(h)
    return bad
N=int(sys.argv[1])
for norot in (False,True):
    fails=[(n,table(n,norot)) for n in range(2,N+1) if table(n,norot)]
    print("norot" if norot else "with rotations", "failing (n,[h]) for n<=%d:"%N, fails)
