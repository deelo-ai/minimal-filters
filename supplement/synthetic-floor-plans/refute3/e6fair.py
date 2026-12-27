import sys,json,statistics as st
sys.path.insert(0,'..')
import analyse, bsp, worlds
from e6scc import sccs
def sc(F):
    V=list(F.V); adj={v:set() for v in V}
    for v in V:
        for y in F.Y: adj[v]|=set(F.succ(v,y))
    return len(sccs(V,adj))==1
res={}
for seed in range(5):
    base=bsp.random_building(12,seed,3,0.3,0.0)
    for f in [0.0,0.1,0.2,0.3,0.4,0.5]:
        got=[]
        for os_ in range(400):
            w=worlds.make_oneway(base,f,os_) if f else base
            F=w.filter('type','room','all')
            if sc(F):
                L,_,_=analyse.beliefs(F); got.append(len(L))
            if len(got)>=10 or f==0: break
        res.setdefault(f,[]).append((seed,got))
        print(seed,f,'strongly-connected samples',len(got),'reach',got,flush=True)
