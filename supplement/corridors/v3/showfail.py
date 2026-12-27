import sys
from enumopt import *
from bmatch import bmatching
n=4; FULL=15
def sh(S): return ''.join(str(i) for i in range(n) if S>>i&1)
sols=enum_covers(n,dels(n),8,2000)
c=0
for ch in sols:
    mx=[set(c) for c in ch]
    sets=list(range(1,FULL+1))
    adj=[[i for i,K in enumerate(mx) if S in K] for S in sets]
    if bmatching(adj,len(sets),len(mx),2)<len(sets):
        c+=1
        if c<=4: print(sorted(['<'.join(sh(S) for S in cc) for cc in ch],key=len))
