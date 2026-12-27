import sys
from math import comb
for n in range(2,int(sys.argv[1])+1):
    a=tuple((i+1)%n for i in range(n)); b=tuple([-1,0]+list(range(2,n)))
    idm=tuple(range(n)); seen={idm}; fr=[idm]
    while fr:
        nf=[]
        for f in fr:
            for g in (a,b):
                h=tuple(-1 if x<0 else g[x] for x in f)
                if h not in seen: seen.add(h); nf.append(h)
        fr=nf
    print(n,len(seen),1+n+sum(k*comb(n,k)**2 for k in range(1,n)),flush=True)
