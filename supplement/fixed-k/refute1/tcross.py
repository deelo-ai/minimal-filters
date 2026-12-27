import sys
from cons import *
rng=random.Random(int(sys.argv[1])); agree=0
def randF(rng):
    n=rng.randint(1,5); Y=['a','b'][:rng.randint(1,2)]; cols=['p','q','r']
    tr={}
    for v in range(n):
        for y in Y:
            S=set(u for u in range(n) if rng.random()<0.3)
            if S: tr[(v,y)]=S
    col={v:frozenset(rng.sample(cols[:rng.randint(2,3)],rng.randint(1,2))) for v in range(n)}
    V0=frozenset(rng.sample(range(n),rng.randint(1,min(2,n))))
    return {'V0':V0,'trans':tr,'col':col,'Y':Y}
for t in range(int(sys.argv[2])):
    F=randF(rng)
    for k in (1,2,3):
        assert sim_exists(F,k)==brute_sim(F,k),F
    agree+=1
# thm3 tiny brute
for t in range(30):
    N=rng.randint(1,2); cl=rand_cnf(N,rng.randint(1,4),rng)
    F=thm3(N,cl); assert brute_sim(F,2)==cnf_sat(N,cl)==sim_exists(F,2)
print('cross ok',agree)
