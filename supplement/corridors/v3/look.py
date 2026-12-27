import sys
from mu import *
from mon import *
from fam import *
def show(S,n): return ''.join(str(i) for i in range(n) if S>>i&1)
gens=eval(sys.argv[1]); n=len(gens[0]); k=int(sys.argv[2])
L=[pinj(g) for g in gens]
r,mx=solve(n,L,(1<<n)-1,idc(n),k,want_model=True)
print(r)
if r:
  for K in sorted(mx,key=lambda K:(-len(K),sorted(K))):
    if len(K)>1: print(sorted([show(S,n) for S in K],key=len))
  print(len(mx), sum(1 for K in mx if len(K)==1))
M=closure(gens,n)
for rk in range(n+1): print(rk, sum(1 for f in M if rank(f)==rk))
