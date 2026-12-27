from math import comb
bad=[]
for n in range(2,301):
    full=2**n-1; fails=[]
    for h in range(1,n):
        best=0
        if h<=n-2:
            A=sum(comb(n,k) for k in range(h+2,n+1))+(h+1)*comb(n,h+1); best=max(best,A)
        for k in range(2,min(h+1,n-1)+1): best=max(best,k*comb(n,k))
        if best<full: fails.append(h)
    if fails: bad.append((n,fails))
print(bad)
