import sys
from cons import *
from math import comb
def chi(n,E):
    for k in range(1,n+1):
        for c in itertools.product(range(k),repeat=n):
            if all(c[u]!=c[w] for u,w in E): return k
    return 0
def FG(n,E,so=False):
    l=1
    while comb(l,l//2)<n: l+=1
    phis=[frozenset(s) for s in itertools.combinations(range(l),l//2)][:n]
    col={'r':frozenset(['1'] if so else ['1','2']),'P':frozenset('1'),'M':frozenset('2')}
    for i in range(l): col[('b',i)]=frozenset(['2'] if so else ['1','2'])
    tr={}
    for u in range(n): tr[('r',('a',u))]={('b',i) for i in phis[u]}
    for ei,(u,w) in enumerate(E):
        A,W=phis[u],phis[w]
        for i in range(l):
            if i in A and i not in W: tr[(('b',i),('y',ei))]={'P'}
            elif i in W and i not in A: tr[(('b',i),('y',ei))]={'M'}
            elif i not in A and i not in W: tr[(('b',i),('y',ei))]={'P','M'}
    Y=[('a',u) for u in range(n)]+[('y',e) for e in range(len(E))]
    return {'V0':frozenset(['r']),'trans':tr,'col':col,'Y':Y}
def TG(n,E):
    T=Det(); r=T.node('12'); xs=[T.child(r,('a',u),'12') for u in range(n)]
    for ei,(u,w) in enumerate(E):
        T.child(xs[u],('y',ei),'1'); T.child(xs[w],('y',ei),'2')
    return T.F(r)
rng=random.Random(int(sys.argv[1])); c=0
for t in range(int(sys.argv[2])):
    n=rng.randint(2,8); p=rng.random()
    E=[(u,w) if rng.random()<.5 else (w,u) for u in range(n) for w in range(u+1,n) if rng.random()<p]
    x=chi(n,E)
    assert minF(FG(n,E))==x,(n,E); assert minF(FG(n,E,True))==x+1; assert minF(TG(n,E))==x
    c+=1
print('col ok',c)
