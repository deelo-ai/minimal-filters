from fractions import Fraction
from math import factorial
def mult(p):
    r=factorial(sum(p))
    for x in p: r//=factorial(x)
    return r
def comps(m):
    if m==0: yield (); return
    for f in range(1,m+1):
        for r in comps(m-f): yield (f,)+r
worst={}
for n in range(4,15):
    best=Fraction(0); arg=None
    for l0 in range(1,n):
        for lam in comps(n-l0):
            l=len(lam)
            if l<2: continue
            s=Fraction(0)
            for j in range(1,l+1):
                s+=Fraction(1, mult(lam[:j])*mult(lam[j:]+(l0,)))
            if s>best: best=s; arg=(lam,l0)
    print(n,float(best),arg)
# monoid of G_n
def monoid(gens,n):
    idm=tuple(range(n)); seen={idm}; st=[idm]
    while st:
        f=st.pop()
        for g in gens:
            h=tuple(g[f[i]] if f[i]>=0 else -1 for i in range(n))
            if h not in seen: seen.add(h); st.append(h)
    return seen
for n in (4,5,6):
    a=tuple((i+1)%n for i in range(n)); b=tuple([-1,0]+list(range(2,n)))
    M=monoid([a,b],n)
    nonperm=sum(1 for f in M if -1 in f)
    tot=sum(mult((k,n-k))**2*factorial(k) for k in range(n))
    print('G',n,'nonperm in <a,b>:',nonperm,'of',tot)
