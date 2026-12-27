import sys,random
from core import *; from cons import *
rng=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); bad=0; tl={}
for t in range(T):
    n=rng.randint(2,8); p=rng.random()
    edges=[(u,w) if rng.random()<.5 else (w,u) for u in range(n) for w in range(u+1,n) if rng.random()<p]
    if not edges: continue
    c=chi(n,edges); tl[c]=tl.get(c,0)+1
    a=minF(TG(n,edges)); F,_=FG(n,edges); b=minF(F); S,_=FG(n,edges,so=True); d=minF(S)
    if a!=c or b!=c or d!=c+1: bad+=1; print('FAIL',n,edges,c,a,b,d)
print('colouring TG/FG/FGso',T,'bad',bad,'chi dist',tl)
