import sys,random,time
from core import *; from comp import *; from cons import *
rng=random.Random(int(sys.argv[1])); bad=0; t0=time.time(); ex=[]
mode=sys.argv[3]
for it in range(int(sys.argv[2])):
    if mode=='rand':
        n=rng.randint(2,8); Y=['a','b','c','d'][:rng.randint(1,4)]
        cs=[frozenset('a'),frozenset('b'),frozenset('ab'),frozenset('c')]
        tr={}
        for v in range(n):
            for y in Y:
                if rng.random()<.6: tr[(v,y)]={rng.randrange(n)}
        col={v:rng.choice(cs) for v in range(n)}
        F=Filt([0],tr,col,Y=Y)
    else:
        N=rng.randint(1,3); cl=rand_cnf(N,rng.randint(1,6),rng); F=thm3_filter(N,cl)
    Ft,kap,r=compress(F,rng)
    R,E=F.reach(); reachv=set(next(iter(S)) for S in R)
    Rt,Et=Ft.reach()
    nonJ=[S for S in Rt if 'J' not in S]
    okb = set(nonJ)=={kap[v] for v in reachv} and all(Ft.C(kap[v])==F.col[v] for v in reachv)
    okJ = all(Ft.C(S)==set().union(*Ft.col.values()) for S in Rt if 'J' in S)
    m1=minsat(F); m2=minsat(Ft)
    if not (okb and okJ and m1==m2): bad+=1; print("FAIL",okb,okJ,m1,m2)
    ex.append((len(F.col),r,len(Ft.col),m1))
print(mode,"comp bad",bad,"examples",ex[:6],"%.1fs"%(time.time()-t0))
