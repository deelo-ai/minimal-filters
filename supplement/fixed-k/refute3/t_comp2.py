import sys,random,time,math
from core import *; from comp import *
import comp as C
rng=random.Random(int(sys.argv[1])); bad=0; t0=time.time(); ex=[]
r=int(sys.argv[3])
for it in range(int(sys.argv[2])):
    n=rng.randint(10,16); Y=['y%d'%i for i in range(rng.randint(6,14))]
    cs=[frozenset('a'),frozenset('b'),frozenset('ab')][:rng.randint(2,3)]
    col={v:rng.choice(cs) for v in range(n)}
    tr={}
    for y in Y:
        for beta in cs:
            L=[v for v in range(n) if col[v]==beta]
            for v in rng.sample(L,min(len(L),rng.randint(0,r))): tr[(v,y)]={rng.randrange(n)}
    F=Filt([0],tr,col,Y=Y)
    # monkeypatch smaller ground sets
    orig=C.find_codes
    def fc(Nn,rr,rg,l0=1):
        return orig(Nn,rr,rg,l0=max(1,math.ceil(math.log2(max(Nn,2)))+ (1 if rr==1 else 3)))
    C.find_codes=fc
    Ft,kap,rr=C.compress(F,rng); C.find_codes=orig
    R,E=F.reach(); reachv=set(next(iter(S)) for S in R); Rt,Et=Ft.reach()
    nonJ=[S for S in Rt if 'J' not in S]
    okb=set(nonJ)=={kap[v] for v in reachv}
    m1=minsat(F); m2=minsat(Ft)
    if not(okb and m1==m2): bad+=1; print("FAIL",okb,m1,m2)
    ex.append((n,rr,len(Ft.col),len(Rt),m1))
print("r<=",r,"bad",bad,ex[:8],"%.1fs"%(time.time()-t0))
