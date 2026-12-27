from pid import encode, valid
from chk import AB
from pysat.solvers import Solver
n=4; Ss=list(range(1,16))
ch,idx,cls=encode(n,Ss,8)
xs=[idx[K] for K in ch]
sols=[]; 
with Solver(name='cadical153',bootstrap_with=cls) as s:
    while s.solve():
        m=set(v for v in s.get_model() if v>0)
        sel=[K for K in ch if idx[K] in m]
        sols.append(sel)
        s.add_clause([-idx[K] for K in sel])  # block exactly this selection (selection = antichain of 8)
print("optimal families:",len(sols))
bad=0; projbad=0
for M in sols:
    assert len(M)==8 and valid(n,Ss,M)[0]
    okY=False
    for y in range(n):
        a,b=AB(M,y,n)
        Sy=[S for S in Ss if not S>>y&1]
        if not valid(n,Sy,a)[0] or not valid(n,Sy,b)[0]: projbad+=1
        if len(M)>=len(a)+len(b): okY=True
    if not okY: bad+=1
print("LemmaY failures",bad,"projection failures",projbad)
