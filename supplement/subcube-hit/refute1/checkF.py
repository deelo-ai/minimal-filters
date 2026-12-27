import itertools, sys
sys.path.insert(0,'.')
from pspace import det, distinguish, dfa_sat
E=[(0,'c',5),(5,'c',4),(4,'b',1),(1,'c',6),(6,'b',2),(2,'b',4),(2,'c',3),(3,'b',0),(3,'c',6)]
col=dict(enumerate([0,1,1,1,1,1,0])); Y=['b','c']
d={}
for u,y,v in E: d.setdefault((u,y),set()).add(v)
order,tr=det(d,frozenset([0]),Y); inc,out=distinguish(order,tr,col,Y)
print('cells',[sorted(S) for S in order])
for k in range(1,6): print('dfa_sat',k,dfa_sat(order,tr,out,Y,k))
# Bad on vertices (deterministic => cell pairs = vertex pairs)
V=range(7); idx={next(iter(S)):i for i,S in enumerate(order)}
bad=lambda u,v:(idx[u],idx[v]) in inc
comp=[(u,v) for u,v in itertools.combinations(V,2) if not bad(u,v)]; print('compatible pairs',comp)
indep=[frozenset(s) for r in range(1,8) for s in itertools.combinations(V,r) if all(not bad(a,b) for a,b in itertools.combinations(s,2))]
mis=[s for s in indep if not any(s<t for t in indep)]; print('MIS',[sorted(s) for s in mis])
def post(S,y): return frozenset(v for u in S for v in d.get((u,y),()))
def closed(cov):
    if not any(0 in U for U in cov): return False
    for U in cov:
        for y in Y:
            P=post(U,y)
            if P and not any(P<=W for W in cov): return False
    return True
for fam,name in [(indep,'any'),(mis,'MIS')]:
    for k in range(1,7):
        sols=[c for c in itertools.combinations(fam,k) if closed(c)]
        if sols: print(name,'min cover',k,'#',len(sols),[[sorted(U) for U in c] for c in sols[:3]]); break
