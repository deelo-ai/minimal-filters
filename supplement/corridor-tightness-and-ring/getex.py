import sys
from satphi import *
from lib import Fam, sortc
n=int(sys.argv[1]); obj=sys.argv[2]; k=int(sys.argv[3])
ch,idx,m,cl=build(n,obj,k)
def st(S): return ''.join(str(i) for i in range(n) if S>>i&1)
with Solver(name='cadical153',bootstrap_with=cl) as s:
    assert s.solve()
    mod=set(l for l in s.get_model() if l>0)
    G=[frozenset(c) for c in ch if idx[frozenset(c)] in mod]
    mx=[c for c in G if not any(c<d for d in G)]
    F=Fam(n,[sortc(c) for c in mx]); print("valid",F.valid(),"count",len(mx),"phi",sum(min(len(c),2) for c in mx))
    for c in F.mx: print([st(S) for S in c])
