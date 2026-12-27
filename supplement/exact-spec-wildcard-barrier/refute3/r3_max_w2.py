# W2-image instance with maximal mu: N=1, act injective (B=2), four 2-literal clauses on the edge (unsatisfiable 2-CNF)
import itertools, numpy as np
from scipy.optimize import linprog
from r3_check import patterns, hit_number, tau_formula, inside
N,B=1,2
A=[('0',),('1',)]; act={('0',):0,('1',):1}
cls=[('*',[l0,l1]) for l0 in ('T0','T1') for l1 in ('T0','T1')]
P=patterns(N,B,A,act,cls); m=N+3*B
h=hit_number(P,m); f,t=tau_formula(N,B,A,act,cls)
pts=[''.join(x) for x in itertools.product('01',repeat=m)]
M=np.array([[1 if inside(p,x) else 0 for x in pts] for p in P])
lp=linprog(np.ones(len(pts)),A_ub=-M,b_ub=-np.ones(len(P)),bounds=(0,None),method='highs')
print('A',len(A),'h',h,'2A+tau',f,'mu',t/len(A),'tau*',lp.fun,'ratio',h/lp.fun)
# general bound: residue class of Hamming weight mod (d+1) hits every d-dim subcube; min class <= 2^N/(d+1)
for Nn in (6,10,14):
  for d in (1,2,3):
    cls_sizes=[sum(1 for a in range(2**Nn) if bin(a).count('1')%(d+1)==r) for r in range(d+1)]
    print('N',Nn,'d',d,'min class frac',min(cls_sizes)/2**Nn,'1/(d+1)',1/(d+1))
