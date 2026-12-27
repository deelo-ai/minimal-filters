import sys
from enumopt import *
from kill_ind_lib import Lib
n=int(sys.argv[1]); ks=[int(a) for a in sys.argv[2].split(',')]; maxsol=int(sys.argv[3])
lib=Lib(n); tot=0; bad=0
for k in ks:
    for ch in enum_covers(n,dels(n),k,maxsol):
        fam=lib.downclose([frozenset(c) for c in ch]); mx=lib.maxel(fam)
        Os=[]
        for y in range(n):
            A,B,a,b=lib.AB(fam,mx,y); Os.append(len(A&B))
        tot+=1
        if min(Os)>0: bad+=1
print('families',tot,'with O_y>0 for all y:',bad)
