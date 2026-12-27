import sys,json
sys.path.insert(0,'..')
import analyse, bsp, worlds
from e6scc import sccs
seed=int(sys.argv[1]); f=float(sys.argv[2]); os_=int(sys.argv[3]); tl=int(sys.argv[4])
base=bsp.random_building(12,seed,3,0.3,0.0)
w=worlds.make_oneway(base,f,os_) if f else base
F=w.filter('type','room','all')
V=list(F.V); adj={v:set() for v in V}
for v in V:
    for y in F.Y: adj[v]|=set(F.succ(v,y))
scc=len(sccs(V,adj))
L,_,_=analyse.beliefs(F)
r=analyse.certified_min(F,f'out/{seed}_{f}_{os_}',tl)
print(json.dumps(dict(seed=seed,f=f,os=os_,scc=scc,reach=len(L),clb=r['clb'],cub=r['cub'],t=r['t'])),flush=True)
