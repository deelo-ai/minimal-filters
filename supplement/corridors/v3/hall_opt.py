import sys
from enumopt import *
from hall import matching
n=int(sys.argv[1]); k=int(sys.argv[2]); maxsol=int(sys.argv[3])
sols=enum_covers(n,dels(n),k,maxsol)
print('covers',len(sols))
FULL=(1<<n)-1
fo=0; fp=0
for ch in sols:
    mx=[set(c) for c in ch]
    odd=[S for S in range(1,FULL+1) if bin(S).count('1')%2==1]
    if matching([[i for i,K in enumerate(mx) if S in K] for S in odd],len(odd))<len(odd): fo+=1
    for x in range(n):
        bx=1<<x
        Ts=[T for T in range(0,FULL+1) if not T&bx]
        if matching([[i for i,K in enumerate(mx) if T in K or (T|bx) in K] for T in Ts],len(Ts))<len(Ts): fp+=1
print('odd fail',fo,'pair fails',fp)
