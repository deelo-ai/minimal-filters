from mu import *
from fam import *
import itertools
n=4; L=G(n)
# class C: cyclic words with nonzero letters in cyclic order 1,2,3 and one 0
chains=set()
for z in range(n):
    pos=[(z+1+i)%n for i in range(3)]
    for r in range(3):
        lab={pos[i]:(i+r)%3+1 for i in range(3)}
        S=[sum(1<<p for p in lab if lab[p]<=j) for j in (1,2,3)]
        chains.add(frozenset(S))
print(len(chains))
fam=set()
for K in chains:
    for r in range(1,len(K)+1):
        for sub in itertools.combinations(K,r): fam.add(frozenset(sub))
fam.add(frozenset([15]))
ok=True
for K in fam:
    for l in L:
        img=frozenset(x for x in (post(l,S) for S in K) if x)
        if img and img not in fam: ok=False; print('not closed',[bin(S) for S in K],[bin(S) for S in img])
print(ok)
