import sys
from nopair_exact import *
from pysat.solvers import Solver
def getD(n, L, d, k):
    cnt=[0]
    def new(): cnt[0]+=1; return cnt[0]
    t={(q,y,r):new() for q in range(k) for y in 'co' for r in range(k)}
    out={(q,x):new() for q in range(k) for x in range(n)}
    R={(b,q):new() for b in range(len(L)) for q in range(k)}
    s=Solver(name='glucose4')
    def ex1(l):
        for c in CardEnc.equals(lits=l,bound=1,top_id=cnt[0],encoding=EncType.pairwise).clauses: s.add_clause(c)
    for q in range(k):
        for y in 'co': ex1([t[q,y,r] for r in range(k)])
        ex1([out[q,x] for x in range(n)])
    s.add_clause([R[0,0]])
    for b in range(len(L)):
        for q in range(k):
            s.add_clause([-R[b,q]]+[out[q,x] for x in L[b]])
            for y,b2 in d[b].items():
                for r in range(k): s.add_clause([-R[b,q],-t[q,y,r],R[b2,r]])
    assert s.solve(); m=set(x for x in s.get_model() if x>0)
    T={(q,y):r for (q,y,r),v in t.items() if v in m}; O={q:x for (q,x),v in out.items() if v in m}
    return T,O
ns=int(sys.argv[1]); E=eval(sys.argv[2]); P=eval(sys.argv[3])
n,succ=world(ns,E,P); L,d=beliefs(n,succ)
print('beliefs'); [print(i,sorted(B),d[i]) for i,B in enumerate(L)]
print(getD(n,L,d,3))
