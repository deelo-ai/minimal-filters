import sys
from mu import *
from fam import two,idc
from poi import *
import ring
def sh(S,n): return ''.join(str(i) for i in range(n) if S>>i&1)
which=sys.argv[1]; n=int(sys.argv[2]); k=int(sys.argv[3])
L={'poi':poi_gens,'popi':popi_gens,'pid':pid_gens}.get(which)
L=L(n) if L else ring.models(n)[which]
r,mx=solve(n,L,(1<<n)-1,idc(n),k,want_model=True)
print(r)
if r:
  for K in sorted(mx,key=lambda K:(len(K),sorted(K))):
    print('  ',[sh(S,n) for S in sorted(K,key=lambda S:bin(S).count('1'))])
