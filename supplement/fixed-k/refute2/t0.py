import sys,random
from core import *
rng=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); bad=0; tally={}
for t in range(T):
    n=rng.randint(2,5); Y=['a','b'][:rng.randint(1,2)]
    cols=[frozenset(x) for x in ([1],[2],[3],[1,2],[2,3])]
    col={v:rng.choice(cols) for v in range(n)}
    trans={}
    for v in range(n):
        for y in Y:
            if rng.random()<.7: trans[(v,y)]=frozenset(rng.sample(range(n),rng.randint(1,2)))
    F=({0} if rng.random()<.6 else {0,1},trans,col,Y)
    for k in (1,2,3):
        a=has_sim(F,k); b=brute_has_sim(F,k)
        tally[(k,a)]=tally.get((k,a),0)+1
        if a!=b: bad+=1; print('MISMATCH',F,k,a,b)
print('solver cross-check',T,'bad',bad,tally)
