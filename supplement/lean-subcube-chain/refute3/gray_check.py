# independent check of G1/G3/G4 + completeness for BRGC (x ^ x>>1), MSB first
def g(n,x): v=x^(x>>1); return [(v>>(n-1-i))&1 for i in range(n)]
bad=0
for n in range(1,13):
    pats=set()
    for x in range(2**n-1):
        a,b=g(n,x),g(n,x+1)
        e=tuple(a[i] if a[i]==b[i] else '*' for i in range(n))
        assert sum(a)%2==x%2
        k=e.index('*'); tail=e[k+1:]
        ok = tail==() or tail==(1,)+(0,)*(len(tail)-1)
        bad+= (not ok) + ((x%2==1)!=(k+1<n)) + (e.count('*')!=1)
        pats.add(e)
    allforms={tuple(u)+('*',)+((1,)+(0,)*(n-2-len(u)) if n-1-len(u)>0 else ()) for L in range(n) for u in __import__('itertools').product((0,1),repeat=L)}
    assert pats==allforms,(n)
print("n<=12 all G1/G3/G4/complete ok, bad=",bad)
