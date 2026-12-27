# Independent check of Prop 3.1 (Gray-code embedding) with abstract types r(g)=(beta(a),beta(b),origin).
import itertools, random, sys
def G(i,n): x=i^(i>>1); return tuple((x>>(n-1-p))&1 for p in range(n))
def beta(bits,n):
    i=0; val=0
    for b in bits: i^=b; val=val*2+i   # decode
    if val==2**n-1: return None
    tau=0
    while (val>>tau)&1: tau+=1
    return n-tau
def run(n,T,Rh,Rv,t0):
    cells=list(itertools.product(range(2**n),repeat=2))
    tiling=None
    for ass in itertools.product(range(T),repeat=len(cells)):
        t=dict(zip(cells,ass))
        if t[(0,0)]!=t0: continue
        if all((t[(i,j)],t[(i+1,j)]) in Rv for i in range(2**n-1) for j in range(2**n)) and all((t[(i,j)],t[(i,j+1)]) in Rh for i in range(2**n) for j in range(2**n-1)):
            tiling=t;break
    l=2*n; addrs=list(itertools.product((0,1),repeat=l))
    typ={g:(beta(g[:n],n),beta(g[n:],n),all(b==0 for b in g)) for g in addrs}
    def forb(t,r,s,r2,k):
        if k<=n: ba,ba2,K,Rel=r[0],r2[0],k,Rv
        else: ba,ba2,K,Rel=r[1],r2[1],k-n,Rh
        return (ba==K and (t,s) not in Rel) or (ba2==K and (s,t) not in Rel)
    hct=None
    for ass in itertools.product(range(T),repeat=len(addrs)):
        t=dict(zip(addrs,ass))
        if any(typ[g][2] and t[g]!=t0 for g in addrs): continue
        ok=all(not forb(t[g],typ[g],t[h],typ[h],k) for g in addrs for k in range(1,l+1) for h in [tuple(b^(1 if p+1==k else 0) for p,b in enumerate(g))])
        if ok: hct=t;break
    return tiling is not None, hct is not None
rng=random.Random(int(sys.argv[1])); res={}
for it in range(int(sys.argv[2])):
    n=int(sys.argv[3]); T=2
    pairs=[(a,b) for a in range(T) for b in range(T)]
    Rh={p for p in pairs if rng.random()<0.6}; Rv={p for p in pairs if rng.random()<0.6}
    a,b=run(n,T,Rh,Rv,rng.randrange(T)); res[(a,b)]=res.get((a,b),0)+1
print(res)
