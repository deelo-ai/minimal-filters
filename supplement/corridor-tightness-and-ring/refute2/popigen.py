import itertools,sys
for n in range(2,8):
    D=-1
    a=tuple((i+1)%n for i in range(n)); b=tuple([D,0]+list(range(2,n)))
    def comp(f,g): return tuple(D if f[i]==D else g[f[i]] for i in range(n))  # f then g
    seen={a,b}; fr=[a,b]
    while fr:
        nf=[]
        for f in fr:
            for g in (a,b):
                h=comp(f,g)
                if h not in seen: seen.add(h); nf.append(h)
        fr=nf
    # OP check: domain listed in cyclic order maps to cyclic order
    def isop(f):
        dom=[i for i in range(n) if f[i]!=D]; img=[f[i] for i in dom]
        if len(img)!=len(set(img)): return False
        if len(img)<=2: return True
        # img must be a cyclic rotation of sorted
        k=img.index(min(img)); r=img[k:]+img[:k]
        return r==sorted(r)
    allop=sum(1 for f in itertools.product(range(-1,n),repeat=n) if isop(f))
    gen_ok=all(isop(f) for f in seen)
    has_id=tuple(range(n)) in seen
    print(n,len(seen),allop,gen_ok,"contains id:",has_id)
