import random, sys
from kill_ind_lib import *
from enumopt import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n)
def stats(mx):
    m=len(mx); s=sum(1 for K in mx if len(K)==1)
    return m,s
worst=None
fams=[]
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,14))]
    fam=lib.close(seeds); fams.append(lib.maxel(fam))
for ch in enum_covers(n,dels(n),2**(n-1),2000 if n==4 else 200): fams.append([frozenset(c) for c in ch])
for k in range(2**(n-1)+1, 2**(n-1)+4):
    for ch in enum_covers(n,dels(n),k,300):
        # only keep covers that are exactly max of their closure (no redundant block)
        blocks=[frozenset(c) for c in ch]
        if any(b<b2 for b in blocks for b2 in blocks if b!=b2): continue
        fams.append(blocks)
from collections import Counter
viol=Counter(); tight=Counter()
for mx in fams:
    m,s=stats(mx)
    v=m-(2**(n-1)+(s-1)/2)
    if v<0: viol[(m,s)]+=1
    if v==0: tight[(m,s)]+=1
print('violations',viol); print('tight',tight)
