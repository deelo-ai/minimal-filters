# verify: the transition monoid <a,b> of G_n contains every partial identity and every
# orientation-preserving bijection between subsets of size <= n-1; and compare its size with |POPI_n|.
import sys, itertools
from math import comb
def check(n):
    # partial injection as tuple img[i] in {-1,0..n-1}
    a=tuple((i+1)%n for i in range(n))
    b=tuple(-1 if i==0 else (0 if i==1 else i) for i in range(n))
    def comp(f,g):  # apply f then g
        return tuple(-1 if f[i]<0 else g[f[i]] for i in range(n))
    idt=tuple(range(n)); seen={idt}; fr=[idt]
    while fr:
        nf=[]
        for f in fr:
            for g in (a,b):
                h=comp(f,g)
                if h not in seen: seen.add(h); nf.append(h)
        fr=nf
    # OP test: domain listed cyclically maps to cyclically ordered image
    def is_op(f):
        dom=[i for i in range(n) if f[i]>=0]
        img=[f[i] for i in dom]
        k=len(img)
        if k<=2: return True
        # img must be a rotation of its sorted version
        s=sorted(img); j=s.index(img[0])
        return img==s[j:]+s[:j]
    allop=0; missing=0
    for f in itertools.product(range(-1,n),repeat=n):
        img=[x for x in f if x>=0]
        if len(set(img))!=len(img): continue
        if is_op(f):
            allop+=1
            if f not in seen: missing+=1
        else:
            assert f not in seen
    return len(seen), allop, missing
for n in range(2,int(sys.argv[1])+1):
    s,al,mi=check(n)
    formula=1+sum(k*comb(n,k)**2 for k in range(1,n))+n  # empty map counted? see below
    print(f"n={n}: |<a,b>|={s}  #OP partial injections={al}  OP not generated={mi}")
