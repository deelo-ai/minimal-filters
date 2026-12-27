import sys, itertools
from enumopt import *
from kill_ind_lib import Lib
n=int(sys.argv[1]); ks=[int(a) for a in sys.argv[2].split(',')]; maxsol=int(sys.argv[3])
lib=Lib(n); FULL=lib.FULL
tot=0; bad=0; dist={}
for k in ks:
    for ch in enum_covers(n,dels(n),k,maxsol):
        fam=lib.downclose([frozenset(c) for c in ch])
        mx=lib.maxel(fam); m=len(mx)
        best=None; goodys=[]
        for y in range(n):
            A,B,a,b=lib.AB(fam,mx,y)
            if m>=a+b: goodys.append(y)
        tot+=1
        if not goodys: bad+=1; print('NO GOOD y', m, [sorted(c) for c in ch])
        dist[len(goodys)]=dist.get(len(goodys),0)+1
print('families',tot,'with no good y',bad,'dist #good y',dist)
