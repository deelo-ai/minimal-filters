import sys,pickle
from ab import AB
from lib import Fam
n=int(sys.argv[1]); fams=pickle.load(open(sys.argv[2],'rb'))
FULL=(1<<n)-1
def st(S): return ''.join(str(i) for i in range(n) if S>>i&1)
nog=0; pure=0; dist={}
for mx in fams:
    assert Fam(n,mx).valid()
    g=[y for y in range(n) if len(mx)>=sum(len(z) for z in AB(mx,y))]
    pu=[y for y in range(n) if all(((K[0]>>y)&1)==((K[-1]>>y)&1) for K in mx)]
    if pu: pure+=1
    dist[len(g)]=dist.get(len(g),0)+1
    if not g:
        nog+=1
        if nog<=4: print("no good y:",[[st(S) for S in K] for K in mx])
print("families",len(fams),"no good y",nog,"with a y-pure element",pure,"dist #good",dist)
