import itertools,sys
def op(dom,img,n):
    # dom sorted; cyclic order of images must be a rotation of sorted order
    k=len(dom)
    if k<=2: return True
    s=sorted(img); i=s.index(img[0])
    return list(img)==s[i:]+s[:i]
for n in range(2,int(sys.argv[1])+1):
    a=tuple((i+1)%n for i in range(n)); b=tuple([-1,0]+list(range(2,n)))
    def comp(f,g): return tuple(-1 if f[i]<0 else g[f[i]] for i in range(n))
    idm=tuple(range(n)); seen={idm}; fr=[idm]
    while fr:
        nf=[]
        for f in fr:
            for g in (a,b):
                h=comp(f,g)
                if h not in seen: seen.add(h); nf.append(h)
        fr=nf
    popi=set()
    for k in range(0,n+1):
        for D in itertools.combinations(range(n),k):
            for E in itertools.permutations(range(n),k):
                if op(D,E,n):
                    f=[-1]*n
                    for x,y in zip(D,E): f[x]=y
                    popi.add(tuple(f))
    print(n,len(seen),len(popi),seen==popi)
