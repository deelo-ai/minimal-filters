from math import comb
fails=[]
for n in range(4,301):
    bad=[]
    for h in range(1,n):
        A = sum(comb(n,k) for k in range(h+2,n+1)) + (h+1)*comb(n,h+1) if h<=n-2 else 0
        B = max([k*comb(n,k) for k in range(2,min(h+1,n-1)+1)]+[0])
        if max(A,B) < 2**n-1: bad.append(h)
    if bad: fails.append((n,bad))
print(fails)
# analytic regimes check: case h<=m-2 A>=2^n-1 ; case h>=m-1: m*C(n,m)>=2^n-1
viol=[]
for n in range(7,301):
    m=n//2
    for h in range(1,n):
        if h<=m-2:
            A=sum(comb(n,k) for k in range(h+2,n+1)) + (h+1)*comb(n,h+1)
            if A<2**n-1: viol.append(('A',n,h))
    if m*comb(n,m)<2**n-1: viol.append(('B',n))
print(viol)
