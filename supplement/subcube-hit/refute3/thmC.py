from r3core import *
import random, itertools
from pysat.solvers import Cadical153
def sep_sat(A,F1,F0,k):
    cl,tr=det(A); n=[0]
    def nv(): n[0]+=1; return n[0]
    r={(q,c):nv() for q in range(k) for c in range(len(cl))}
    d={(q,y,p):nv() for q in range(k) for y in A.Y for p in range(k)}
    acc={q:nv() for q in range(k)}
    C=[[r[0,0]]]
    for q in range(k):
        for y in A.Y:
            C.append([d[q,y,p] for p in range(k)])
            for a,b in itertools.combinations(range(k),2): C.append([-d[q,y,a],-d[q,y,b]])
        for c,S in enumerate(cl):
            if S&F1: C.append([-r[q,c],acc[q]])
            if S&F0: C.append([-r[q,c],-acc[q]])
            for y in A.Y:
                if (c,y) in tr:
                    for p in range(k): C.append([-r[q,c],-d[q,y,p],r[p,tr[c,y]]])
    with Cadical153(bootstrap_with=C) as s: return s.solve()
rng=random.Random(3); done=0
while done<80:
    n=rng.randint(2,6); Y='ab'
    E=[(u,y,v) for u in range(n) for y in Y for v in range(n) if rng.random()<0.25]
    I=[0]; F1={v for v in range(n) if rng.random()<0.3}; F0={v for v in range(n) if v not in F1 and rng.random()<0.3}
    A=Flt(Y,E,{v:0 for v in range(n)},I)
    cl,_=det(A)
    if any(S&F1 and S&F0 for S in cl): continue
    k=1
    while not sep_sat(A,frozenset(F1),frozenset(F0),k): k+=1
    E2=E+[(f,'$','o1') for f in F1]+[(f,'$','o0') for f in F0]
    col={v:0 for v in range(n)}; col['o0']=0; col['o1']=1
    Fp=Flt(list(Y)+['$'],E2,col,I); assert is_sso(Fp)
    L1=any(S&F1 for S in cl)
    assert minsim(Fp)==k+int(L1),(E,F1,F0,k)
    done+=1
print('Thm C(ii) identity ok on',done)
