import sys,random
from core import *
rng=random.Random(int(sys.argv[1])); bad=0; n_sso=0; res={}
def prop2(F):
    R,E=F.reach(); rv=set().union(*R)
    U=set().union(*(F.col[v] for v in rv))
    if len(U)<=1: return True
    if len(U)>=3: return False
    for y in F.Y:
        succ={}
        for u in rv:
            for v in F.tr.get((u,y),()):
                if v in rv or True: succ.setdefault(F.col[u],set()).add(F.col[v])
        if any(len(s)>1 for s in succ.values()): return False
    return True
for it in range(int(sys.argv[2])):
    n=rng.randint(2,7); Y=['a','b','c'][:rng.randint(1,3)]
    col={v:{rng.choice('12')} for v in range(n)}
    tr={}
    for v in range(n):
        for y in Y:
            if rng.random()<.6:
                c=rng.choice('12'); cand=[u for u in range(n) if c in col[u]]
                tr[(v,y)]=set(rng.sample(cand,min(len(cand),rng.randint(1,2))))
    F=Filt(rng.sample(range(n),rng.randint(1,2)),tr,col,Y=Y)
    R,E=F.reach()
    if not all(len(F.C(S))==1 for S in R): continue
    n_sso+=1; a=prop2(F); b=sat_le(F,2)
    res[b]=res.get(b,0)+1
    if a!=b: bad+=1; print("FAIL")
print("SSO instances",n_sso,"bad",bad,res)
