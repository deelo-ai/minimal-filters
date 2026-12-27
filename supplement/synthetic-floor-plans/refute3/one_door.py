import sys,json
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import analyse,bsp,worlds
from e6scc import sccs
seed=int(sys.argv[1]); types=int(sys.argv[2]); tl=int(sys.argv[3])
base=bsp.random_building(12,seed,types,0.3,0.0)
def strong(F):
    V=list(F.V); adj={v:set() for v in V}
    for v in V:
        for y in F.Y: adj[v]|=set(F.succ(v,y))
    return len(sccs(V,adj))==1
F0=base.filter('type','room','all')
L0=analyse.beliefs(F0)[0]
if len(L0)>45: print(json.dumps(dict(seed=seed,types=types,skip=len(L0)))); sys.exit()
r0=analyse.certified_min(F0,f'out/od_{seed}_{types}_base',tl)
print(json.dumps(dict(seed=seed,types=types,door='base',reach=len(L0),lb=r0['clb'],ub=r0['cub'])),flush=True)
for (i,typ,pos,a,b,d,ow) in base.doors:
    if ow is not None: continue
    for fwd in (True,False):
        ch={("E",True):">",("E",False):"<",("S",True):"v",("S",False):"^"}[(d,fwd)]
        w=worlds._with_doors(base,{i:ch},f"_od{i}{fwd}",keep_types=True)
        F=w.filter('type','room','all')
        if not strong(F): continue
        L=analyse.beliefs(F)[0]
        r=analyse.certified_min(F,f'out/od_{seed}_{types}_{i}_{fwd}',tl)
        print(json.dumps(dict(seed=seed,types=types,door=i,fwd=fwd,reach=len(L),lb=r['clb'],ub=r['cub'])),flush=True)
