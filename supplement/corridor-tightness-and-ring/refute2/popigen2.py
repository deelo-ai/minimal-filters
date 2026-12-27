from math import comb
for n in range(2,11):
    D=-1
    a=tuple((i+1)%n for i in range(n)); b=tuple([D,0]+list(range(2,n)))
    def comp(f,g): return tuple(D if f[i]==D else g[f[i]] for i in range(n))
    seen={a,b}; fr=[a,b]
    while fr:
        nf=[]
        for f in fr:
            for g in (a,b):
                h=comp(f,g)
                if h not in seen: seen.add(h); nf.append(h)
        fr=nf
    def isop(f):
        dom=[i for i in range(n) if f[i]!=D]; img=[f[i] for i in dom]
        if len(img)!=len(set(img)): return False
        if len(img)<=2: return True
        k=img.index(min(img)); r=img[k:]+img[:k]; return r==sorted(r)
    print(n,len(seen),1+sum(k*comb(n,k)**2 for k in range(1,n+1)),all(isop(f) for f in seen),flush=True)
