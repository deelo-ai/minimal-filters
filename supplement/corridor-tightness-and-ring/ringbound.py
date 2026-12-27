from math import comb
def ok(n):
    bad=[]
    for h in range(1,n):
        A=sum(comb(n,k) for k in range(h+2,n+1))+(h+1)*comb(n,h+1)
        B=max(k*comb(n,k) for k in range(2,h+2))
        if max(A,B)<2**n-1: bad.append((h,A,B,2**n-1))
    return bad
for n in range(2,41):
    b=ok(n)
    if b: print(n,b)
print("checked n<=40")
