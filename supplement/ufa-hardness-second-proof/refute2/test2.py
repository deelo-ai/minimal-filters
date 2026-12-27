import sys, random, itertools, time
from fn import *
from sepsat import *
def hit(fam,m):
    pts=list(itertools.product('01',repeat=m))
    for h in range(1,len(pts)+1):
        for H in itertools.combinations(pts,h):
            if all(any(all(p[i]=='*' or p[i]==x[i] for i in range(m)) for x in H) for p in fam): return h
seed=int(sys.argv[1]); N=int(sys.argv[2]); m=int(sys.argv[3]); npr=int(sys.argv[4])
rng=random.Random(seed)
T=2**(npr+1)-1
for it in range(N):
    fam=random_family(m,rng,rng.choice([0.2,0.4,0.7]))
    h=hit(fam,m)
    out=[]
    for name,dfa,merged in [('min',min_layered_dfa(fam,m),False),('trie',trie_dfa(fam,m),True)]:
        V0,E=build_FN(m,npr,dfa,merged)
        res,o=explore(V0,E)
        nprefix=len({w for w,c in res if '#' not in w and not any(x in ('K',) for x in w)})
        t0=time.time()
        ms,cq,nn=min_sep(res)
        out.append((name,ms,cq,nn,round(time.time()-t0,1)))
    Pmax=(3**(m+1)-1)//2
    lo=h*T+1; hi=h*T+Pmax+2
    ok=all(lo<=x[1]<=hi for x in out) and out[0][1]==out[1][1]
    print('fam',''.join(''.join(p)+',' for p in fam),'h',h,'T',T,'bounds',(lo,hi),out,'OK' if ok else 'FAIL',flush=True)
