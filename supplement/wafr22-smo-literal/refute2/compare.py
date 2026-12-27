"""Check that the claimed filter F (their tiling_red.build_filter) realises exactly the table
(my spec.py), by product BFS over (info state of F, spec state), and that F is SSO,
vertex-single-output, and a union of N+1 partial DFAs (each V0 vertex's reachable part deterministic)."""
import sys, random
sys.path.insert(0,'..')
from collections import deque
import tiling_red as TR
from filtertools import Filter
import spec as SP

def check(T,H,Vr,t0,n):
    I=TR.Inst(T,H,Vr,t0,n); V,V0,Y,delta,col=TR.build_filter(I)
    F=Filter(V,V0,Y,delta,col)
    J=SP.Tiling(T,H,Vr,t0,n); st,tr,out=SP.build_spec(J)
    assert set(Y)==set(J.symbols())
    # vertex single output
    vso=all(len(col[v])==1 for v in V)
    # determinism of every vertex
    det=all(len(ts)<=1 for ts in delta.values())
    seen={(F.V0,st)}; dq=deque(seen); bad=[]
    while dq:
        S,s=dq.popleft()
        cu=F.Cunion(S)
        if cu!=frozenset([out[s]]): bad.append(('out',S,s,cu)); continue
        for y in Y:
            S2=F.step(S,y); has=y in tr[s]
            if bool(S2)!=has: bad.append(('dom',s,y,bool(S2))); continue
            if has:
                p=(S2,tr[s][y])
                if p not in seen: seen.add(p); dq.append(p)
    return len(V),vso,det,len(seen),bad[:5]

if __name__=='__main__':
    random.seed(int(sys.argv[1]))
    for n,T in [(1,[1,2]),(1,[1,2,3]),(2,[1,2])]:
        for rep in range(int(sys.argv[2])):
            pairs=[(a,b) for a in T for b in T]
            H=[p for p in pairs if random.random()<.5]; Vr=[p for p in pairs if random.random()<.5]
            r=check(T,H,Vr,random.choice(T),n)
            print(n,len(T),r[:4],'mismatches',r[4])
