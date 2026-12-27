from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def ev(n,H):
    p=[0]*(n+1)
    for b,h in enumerate(H):
        for a in range(1 if b==0 else 0, h+1):
            if 1<=b+a<=n-1: p[b+a]+=1
    TB=sum((1 if k==1 else max(1,p[k-1]))*C(n-(p[k] if k<n else 0),k-(p[k] if k<n else 0)) for k in range(1,n+1))
    B=max(p[k-1]*comb(n,k) for k in range(2,n+1))
    return TB,B,p[1:n]
for n in range(4,30):
    H=[n-1,n-2]+[0]*(n-2)
    TB,B,p=ev(n,H)
    print(n,TB,3*2**(n-3),B,3*comb(n,n//2),2**(n-1),max(TB,B)<2**(n-1))
