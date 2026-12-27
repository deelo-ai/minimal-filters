import pickle, sys
sys.path.insert(0,'.')
from pidcheck import valid, maxel, projA, projB
d=pickle.load(open('../opt4_8.pkl','rb'))
def dec(m): return frozenset(i for i in range(4) if m>>i&1)
fams=set(); nvalid=0; nogood=0; sizes=set()
for F in d:
    M=[frozenset(dec(m) for m in K) for K in F]
    fams.add(frozenset(M)); sizes.add(len(M))
    ok,_=valid(M,4); nvalid+=ok
    good=[y for y in range(4) if len(M)>=len(maxel(projA(M,y)))+len(maxel(projB(M,y)))]
    if not good: nogood+=1
print("families",len(d),"distinct",len(fams),"sizes",sizes,"valid",nvalid,"no good y",nogood)
