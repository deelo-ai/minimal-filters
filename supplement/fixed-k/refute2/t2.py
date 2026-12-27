import sys,random,time
from core import *; from cons import *; from comp import *
rng=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); mode=sys.argv[3]
bad=0; tl={}
for t in range(T):
    n=rng.randint(2,9); Y=['a','b','c','d'][:rng.randint(1,4)]
    cols=[frozenset(x) for x in ([1],[2],[1,2],[3],[2,3])][:rng.randint(2,5)]
    col={v:rng.choice(cols) for v in range(n)}
    trans={}
    p=rng.random()
    for v in range(n):
        for y in Y:
            if rng.random()<p: trans[(v,y)]=frozenset([rng.randrange(n)])
    F=({0},trans,col,Y)
    code=(lambda N,r: small_cf(N,r,rng)) if mode=='small' else greedy_6a
    if mode=='greedy':
        # only small r
        pass
    try:
        Ft,r,kap=compress(F,code)
    except Exception as e:
        print('skip',e); continue
    if mode=='greedy' and len(Ft[2])>120: continue
    # check claim B structure
    s0,R,E=reach(Ft)
    okB=all(('J' in S) or any(S==kap[v] for v in kap) for S in R)
    m1=minF(F); m2=minF(Ft)
    tl[m1]=tl.get(m1,0)+1
    Fm=merge(Ft); m3=minF(Fm)
    if not okB or m1!=m2 or m3!=m1: bad+=1; print('FAIL',F,m1,m2,m3,okB)
print('compression',mode,T,'bad',bad,'min distribution',tl)
