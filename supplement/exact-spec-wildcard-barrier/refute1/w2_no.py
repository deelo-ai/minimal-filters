# Deliberate NO instance satisfying W2's hypothesis: N=1 (A=2), act(a)=a (B=2), all four 2-clauses on x0,x1.
# Also N=2 (A=4) instance: complete 2-CNF contradictions on pairs inside 1-dim spans (tests).
import itertools, sys
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from scipy.optimize import linprog
import numpy as np
T={0:'11*',1:'1*1'}
GAM=['0**','1**','*0*','*1*','**0','**1','*01']
def pts(p): return [''.join(x) for x in itertools.product(*[[c] if c!='*' else ['0','1'] for c in p])]
def solve(N,B,act,clauses):
    addrs=[''.join(x) for x in itertools.product('01',repeat=N)]
    pats=[]
    for a in addrs:
        for g in GAM:
            bl=['111']*B; bl[act[a]]=g; pats.append(a+''.join(bl))
    for alpha,lets in clauses: pats.append(alpha+''.join(lets))
    P=sorted({p for q in pats for p in pts(q)}); vid={p:i+1 for i,p in enumerate(P)}
    w=WCNF()
    for q in pats: w.append([vid[p] for p in pts(q)])
    for p in P: w.append([-vid[p]],weight=1)
    r=RC2(w); h=sum(1 for x in r.compute() if x>0)
    M=np.zeros((len(pats),len(P)))
    for i,q in enumerate(pats):
        for p in pts(q): M[i,vid[p]-1]=1
    tau=linprog(np.ones(len(P)),A_ub=-M,b_ub=-np.ones(len(pats)),method='highs').fun
    return len(addrs),h,tau
# instance 1
cl=[('*',[T[s0],T[s1]]) for s0 in (0,1) for s1 in (0,1)]
A,h,tau=solve(1,2,{'0':0,'1':1},cl); print("inst1 A",A,"h",h,"tau*",tau,"ratio",h/tau)
# instance 2: N=2, act(a)=int(a,2) (B=4); on each of the 4 edges of the square, all four 2-clauses.
act={a:int(a,2) for a in ['00','01','10','11']}
cl=[]
for alpha in ['0*','1*','*0','*1']:
    for s0 in (0,1):
        for s1 in (0,1):
            lets=['***']*4  # placeholder for blocks not in span: use 111-containing letter; T0 is fine
            span=[a for a in act if all(c=='*' or c==b for c,b in zip(alpha,a))]
            lets=['11*']*4
            lets[act[span[0]]]=T[s0]; lets[act[span[1]]]=T[s1]
            cl.append((alpha,lets))
A,h,tau=solve(2,4,act,cl); print("inst2 A",A,"h",h,"tau*",tau,"ratio",h/tau, "(mu predicted 2/4 -> h=10)")
