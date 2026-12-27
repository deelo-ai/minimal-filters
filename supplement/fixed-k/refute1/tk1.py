import sys
from cons import *
def k1F(N,cl):
    tr={}; col={}
    for i in range(N+1): col[('g',i)]=frozenset(['G'])
    for i in range(N):
        for b in (0,1): tr[(('g',i),('y',i,b))]={('g',i+1)}
    tr[(('g',N),'z')]={'beta'}; col['beta']=frozenset(['B']); col['gamma']=frozenset(['G'])
    for j,K in enumerate(cl):
        col[('c',j)]=frozenset(['G'])
        for i in range(N):
            for b in (0,1):
                if not any(L==(i,bool(b)) for L in K): tr[(('c',j),('y',i,b))]={('c',j)}
        tr[(('c',j),'z')]={'gamma'}
    Y=[('y',i,b) for i in range(N) for b in (0,1)]+['z']
    return {'V0':frozenset([('g',0)]+[('c',j) for j in range(len(cl))]),'trans':tr,'col':col,'Y':Y}
rng=random.Random(int(sys.argv[1])); cnt=[0,0]
for t in range(int(sys.argv[2])):
    N=rng.randint(1,6); cl=rand_cnf(N,rng.randint(1,5*N),rng); s=cnf_sat(N,cl)
    assert sim_exists(k1F(N,cl),1)==(not s); cnt[s]+=1
print('k1 ok',cnt)
