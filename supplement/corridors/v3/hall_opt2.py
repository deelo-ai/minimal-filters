import sys
from enumopt import *
from hall import matching
n=int(sys.argv[1]); k=int(sys.argv[2]); maxsol=int(sys.argv[3])
sols=enum_covers(n,dels(n),k,maxsol)
FULL=(1<<n)-1
def sh(S): return ''.join(str(i) for i in range(n) if S>>i&1)
allfail=0; shown=0
for ch in sols:
    mx=[set(c) for c in ch]
    good=[]
    for x in range(n):
        bx=1<<x
        Ts=[T for T in range(0,FULL+1) if not T&bx]
        if matching([[i for i,K in enumerate(mx) if T in K or (T|bx) in K] for T in Ts],len(Ts))==len(Ts): good.append(x)
    if len(good)<n and shown<2:
        shown+=1; print('good x',good,[ '<'.join(sh(S) for S in c) for c in ch])
    if not good: allfail+=1
print('covers',len(sols),'covers with no good x',allfail)
