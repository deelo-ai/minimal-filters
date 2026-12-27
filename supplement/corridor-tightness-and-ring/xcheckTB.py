# cross-check: brute-force TB (enumerating sets, gaps) == closed formula TB, for every down-set, n<=7
import sys
from math import comb
from poibound import downsets, bound
def C(a,b): return comb(a,b) if 0<=b<=a else 0
for n in range(2,8):
    bad=0; Ds=downsets(n)
    for T in Ds:
        p=[0]*(n+1)
        for (b,a) in T: p[b+a]+=1
        f=sum((1 if k==1 else max(1,p[k-1]))*C(n-(p[k] if k<n else 0),k-(p[k] if k<n else 0)) for k in range(1,n+1))
        if f!=bound(n,T): bad+=1
    print(n,len(Ds),"mismatches",bad)
