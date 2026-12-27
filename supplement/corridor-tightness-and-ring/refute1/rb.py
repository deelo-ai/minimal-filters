from math import comb
import sys
N=int(sys.argv[1])
bad=[]
for n in range(2,N+1):
    fails=[]
    for h in range(1,n):
        best=0
        if h<=n-2:
            A=sum(comb(n,k) for k in range(h+2,n+1))+(h+1)*comb(n,h+1)
            best=max(best,A)
        for k in range(2,min(h+1,n-1)+1):
            best=max(best,k*comb(n,k))
        if best<2**n-1: fails.append((h,best))
    if fails: bad.append((n,fails))
print(bad)
