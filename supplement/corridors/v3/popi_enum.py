import sys
from enumopt import enum_covers
from mu import post
from fam import G
n=int(sys.argv[1]); k=int(sys.argv[2])
L=G(n)
letters=[(lambda S,l=l: post(l,S)) for l in L]
sols=enum_covers(n,letters,k,5000)
from collections import Counter
print('covers of size<=',k,':',len(sols))
print(Counter(tuple(sorted(len(c) for c in ch)) for ch in sols).most_common(10))
