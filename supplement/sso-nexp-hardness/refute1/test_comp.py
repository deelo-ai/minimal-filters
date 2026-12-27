# Lemma 7.1 check on random small SSO filters: min(F^2) == min(F)+1, exact (no symmetry breaking).
import random, sys
from r1 import Filt, check_sso, sat_k
def minf(F, cap=12):
    for k in range(1, cap+1):
        if sat_k(F, k): return k
    return None
def compress(F):
    G=Filt(); cols=sorted(set(F.col.values()),key=repr)
    for v in F.col: G.v(v,0)
    G.v('ONE',1); G.v('ZERO',0)
    for (a,y),S in F.E.items():
        for b in S: G.e(a,y,b)
    for v in F.col:
        for c in cols: G.e(v,('!',c),'ONE' if F.col[v]==c else 'ZERO')
    G.V0=list(F.V0); return G
rng=random.Random(int(sys.argv[1])); cnt=0; tried=0
while cnt<int(sys.argv[2]):
    tried+=1
    n=rng.randint(3,7); F=Filt()
    for i in range(n): F.v(i, rng.randrange(3))
    for i in range(n):
        for y in 'ab':
            for j in range(n):
                if rng.random()<float(sys.argv[3]): F.e(i,y,j)
    F.V0=rng.sample(range(n), rng.choice([1,1,2]))
    if not F.E: continue
    ok,_=check_sso(F)
    if not ok: continue
    m1=minf(F); G=compress(F); assert check_sso(G)[0]; m2=minf(G)
    print(n, m1, m2, 'OK' if m2==m1+1 else 'MISMATCH', flush=True); cnt+=1
