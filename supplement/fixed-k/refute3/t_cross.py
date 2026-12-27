# SAT encoding vs brute-force DFA enumeration on random nondeterministic filters
import sys,random,time
from core import *
rng=random.Random(int(sys.argv[1])); bad=0; cnt={}
for it in range(int(sys.argv[2])):
    n=rng.randint(2,5); Y=['a','b']; cols=['1','2','3']
    tr={}
    for v in range(n):
        for y in Y:
            if rng.random()<.7: tr[(v,y)]=set(rng.sample(range(n),rng.randint(1,2)))
    col={v:set(rng.sample(cols,rng.randint(1,2))) for v in range(n)}
    F=Filt(rng.sample(range(n),rng.randint(1,2)),tr,col,Y=Y)
    for k in (1,2,3):
        a=sat_le(F,k); b=brute_le(F,k)
        if a!=b: bad+=1; print("MISMATCH",k)
        cnt[(k,a)]=cnt.get((k,a),0)+1
print("cross bad",bad,cnt)
