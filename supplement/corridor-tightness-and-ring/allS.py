import sys
from satS import minimum
n=int(sys.argv[1]); FULL=(1<<n)-1
P=list(range(1,1<<n))
# enumerate hereditary families (down-sets of nonempty sets) via antichains of facets
res=[]
def downsets():
    # recursive: decide each set in order of decreasing size
    order=sorted(P,key=lambda S:-bin(S).count('1'))
    out=[]
    def rec(i,cur):
        if i==len(order):
            out.append(frozenset(cur)); return
        S=order[i]
        # S forced in if some superset in cur
        forced=any((T&S)==S for T in cur)
        if forced: rec(i+1,cur|{S})
        else:
            rec(i+1,cur); rec(i+1,cur|{S})
    rec(0,frozenset())
    return [d for d in out if d]
seen={}
import itertools
def canon(Ss):
    best=None
    for p in itertools.permutations(range(n)):
        img=tuple(sorted(sum(1<<p[i] for i in range(n) if S>>i&1) for S in Ss))
        if best is None or img<best: best=img
    return best
cnt=0
for d in downsets():
    c=canon(d)
    if c in seen: continue
    k=minimum(n,sorted(d),lo=1)
    seen[c]=k
    sizes=[bin(S).count('1') for S in d]
    chi=sum((-1)**(s-1) for s in sizes)
    facets=[S for S in d if not any(T!=S and T&S==S for T in d)]
    print(len(d),k,"chi",chi,"fac",len(facets),"2k-|S|",2*k-len(d),sorted(bin(f)[2:].zfill(n) for f in facets))
