from r3core import *
import itertools
E=[(0,'c',5),(5,'c',4),(4,'b',1),(1,'c',6),(6,'b',2),(2,'b',4),(2,'c',3),(3,'b',0),(3,'c',6)]
col=dict(enumerate([0,1,1,1,1,1,0]))
F=Flt('bc',E,col,[0])
print('sso',is_sso(F))
for k in range(1,6): print('k',k,sat_sim(F,k))
B=badrel(F); V=sorted(F.V)
ind=[frozenset(S) for r in range(1,8) for S in itertools.combinations(V,r) if all((u,v) not in B for u in S for v in S)]
mis=[S for S in ind if not any(S<T for T in ind)]
print('compatible pairs',[S for S in ind if len(S)==2]); print('MIS',mis)
def closed(cov):
    if not any(F.V0<=U for U in cov): return False
    return all(any(F.post(U,y)<=W for W in cov) for U in cov for y in F.Y if F.post(U,y))
for fam,name in ((ind,'all-indep'),(mis,'MIS-only')):
    for k in range(1,7):
        sols=[c for c in itertools.combinations(fam,k) if closed(c)]
        if sols: print(name,'min cover',k,'#',len(sols),[sorted(map(sorted,c)) for c in sols[:3]]); break
