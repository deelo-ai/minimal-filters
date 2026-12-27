import random, sys
sys.path.insert(0,'..')
from rawsolve import raw_le
from r1core import Filt, min_le
rng=random.Random(int(sys.argv[1])); bad=0; dist={}
for r in range(int(sys.argv[2])):
    n=rng.choice([3,4,5,6]); L=['a','b','c']
    delta={(q,a):rng.randrange(n) for q in range(n) for a in L if rng.random()<0.7}
    col=[frozenset(c for c in range(3) if rng.random()<0.5) or frozenset([rng.randrange(3)]) for q in range(n)]
    F=('q0'==0, )
    Fm=(0,delta,{q:col[q] for q in range(n)},L)
    for k in range(1,n):
        a=raw_le(Fm,k)[0]; b=min_le(Filt(n,0,delta,col,L),k)[0]
        dist[(k,a,b)]=dist.get((k,a,b),0)+1
        if a!=b: bad+=1; print('MISMATCH',delta,col,k,a,b)
print('bad',bad,dist)
