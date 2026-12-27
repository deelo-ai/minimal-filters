import itertools, random, sys
from fractions import Fraction
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
import numpy as np
from scipy.optimize import linprog
def pts(m): return list(itertools.product('01',repeat=m))
def inp(s,p): return all(c=='*' or c==x for x,c in zip(s,p))
def h(F,m):
    P=pts(m); star=[[i+1 for i,s in enumerate(P) if inp(s,p)] for p in F]
    for k in range(1,len(F)+1):
        cnf=CardEnc.atmost(list(range(1,len(P)+1)),bound=k,top_id=len(P),encoding=EncType.seqcounter)
        with Glucose4(bootstrap_with=cnf.clauses+star) as S:
            if S.solve(): return k
def tau(F,m):
    P=pts(m); A=np.array([[1.0 if inp(s,p) else 0 for s in P] for p in F])
    r=linprog(np.ones(len(P)),A_ub=-A,b_ub=-np.ones(len(F)),bounds=(0,None),method='highs'); return r.fun
def prod(F,G): return [p+q for p in F for q in G]
C=['0***0','10***','*10**','**10*','***11']
print('C5 h',h(C,5),'tau',tau(C,5))
CC=prod(C,C); print('C5xC5 h',h(CC,10),'tau',tau(CC,10))
random.seed(int(sys.argv[1])); bad=0; lt=0
for t in range(int(sys.argv[2])):
    m1=random.choice([2,3]); m2=random.choice([2,3])
    F=list({''.join(random.choice('01**') for _ in range(m1)) for _ in range(random.randint(1,7))})
    G=list({''.join(random.choice('01**') for _ in range(m2)) for _ in range(random.randint(1,7))})
    hF,hG,hP=h(F,m1),h(G,m2),h(prod(F,G),m1+m2); tF,tG,tP=tau(F,m1),tau(G,m2),tau(prod(F,G),m1+m2)
    ok = abs(tP-tF*tG)<1e-6 and hP<=hF*hG and hP>=tF*hG-1e-6 and hP>=hF*tG-1e-6
    if not ok: bad+=1; print('FAIL',F,G,hF,hG,hP,tF,tG,tP)
    if hP<hF*hG: lt+=1
print('done bad',bad,'strict',lt)
