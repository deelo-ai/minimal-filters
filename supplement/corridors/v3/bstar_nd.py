# Theorem B* sanity check: letters = all rank-(n-1) partial injections PLUS random nondeterministic letters
import random, sys
from mu import *
from rankn1 import rank_n1_gens
from fam import two, idc
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); trials=int(sys.argv[3])
base=rank_n1_gens(n)
res=[]
for t in range(trials):
    extra=[[[j for j in range(n) if random.random()<0.4] for i in range(n)] for _ in range(random.randint(1,3))]
    cols=[random.choice([1,2,3]) for _ in range(n)]
    if not any(cols[u]&cols[v]==0 for u in range(n) for v in range(n)): cols[0]=1; cols[1]=2
    m,_,_=minimum(n,base+extra,(1<<n)-1,cols,lo=2**n-2)
    res.append(m)
print('n',n,'minima',sorted(set(res)),'expected',2**n-1)
