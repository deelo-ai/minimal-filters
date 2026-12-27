# Independent refuter code: h via SAT (cardinality via pysat CardEnc), tau* via scipy LP.
import itertools, random, sys
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from scipy.optimize import linprog
import numpy as np

def pts(m): return list(itertools.product('01', repeat=m))
def inp(s,p): return all(c=='*' or c==x for x,c in zip(s,p))

def h(F):
    m=len(F[0]); P=pts(m)
    # vars 1..|P|
    for k in range(1,len(F)+1):
        cl=[[i+1 for i,s in enumerate(P) if inp(s,p)] for p in F]
        enc=CardEnc.atmost(lits=list(range(1,len(P)+1)),bound=k,top_id=len(P),encoding=EncType.seqcounter)
        with Glucose4(bootstrap_with=cl+enc.clauses) as g:
            if g.solve(): return k
def tau(F):
    m=len(F[0]); P=pts(m)
    A=np.array([[1.0 if inp(s,p) else 0.0 for s in P] for p in F])
    r=linprog(np.ones(len(P)),A_ub=-A,b_ub=-np.ones(len(F)),bounds=(0,None),method='highs')
    return r.fun
def prod(F,G): return [p+q for p in F for q in G]
def H(n): return sum(1/i for i in range(1,n+1))
def Delta(F):
    m=len(F[0]); return max(sum(inp(s,p) for p in F) for s in pts(m))

C5=['0***0','10***','*10**','**10*','***11']
print('C5 h',h(C5),'tau',tau(C5))
CC=prod(C5,C5); print('C5xC5 h',h(CC),'tau',tau(CC))
random.seed(int(sys.argv[1])); fails=0; strict=0; N=int(sys.argv[2])
for t in range(N):
    m=random.choice([2,3]); m2=random.choice([2,3])
    F=list({''.join(random.choice('01**') for _ in range(m)) for _ in range(random.randint(1,7))})
    G=list({''.join(random.choice('01**') for _ in range(m2)) for _ in range(random.randint(1,7))})
    hF,hG,tF,tG=h(F),h(G),tau(F),tau(G); FG=prod(F,G); hFG=h(FG); tFG=tau(FG)
    ok = abs(tFG-tF*tG)<1e-6 and hFG<=hF*hG and hFG>=tF*hG-1e-6 and hFG>=hF*tG-1e-6 and hF<=H(Delta(F))*tF+1e-6
    if not ok: fails+=1; print('FAIL',F,G,hF,hG,tF,tG,hFG,tFG)
    if hFG<hF*hG: strict+=1
print('pairs',N,'fails',fails,'strict h(FxG)<h(F)h(G):',strict)
