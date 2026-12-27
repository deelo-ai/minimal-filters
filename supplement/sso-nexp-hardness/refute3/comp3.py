import random,sys
from r3 import Filt,is_sso,sat_sim
def minf(F,cap=12):
    for k in range(1,cap+1):
        if sat_sim(F,k): return k
    return None
def compress(F):
    G=Filt(); C=sorted(set(F.col.values()),key=repr)
    for v in F.col: G.v(v,0)
    G.v('ONE',1); G.v('ZERO',0); G.init=set(F.init)
    for (a,y),bs in F.tr.items():
        for b in bs: G.e(a,y,b)
    for v in F.col:
        for c in C: G.e(v,('!',c),'ONE' if F.col[v]==c else 'ZERO')
    return G
rng=random.Random(int(sys.argv[1])); done=0; tries=0
while done<int(sys.argv[2]) and tries<200000:
    tries+=1
    n=rng.randint(3,7); nc=rng.randint(2,4); Y=['a','b']
    F=Filt()
    for v in range(n): F.v(v,rng.randrange(nc))
    F.init={0} if rng.random()<.6 else {0,1}
    for v in range(n):
        for y in Y:
            for w in range(n):
                if rng.random()<0.17: F.e(v,y,w)
    F.Y=set(Y)
    if not is_sso(F) or len(set(F.col.values()))<2: continue
    m=minf(F); G=compress(F); m2=minf(G,cap=14)
    print(n,len(F.tr),m,m2,'OK' if m2==m+1 else 'MISMATCH',flush=True); done+=1
