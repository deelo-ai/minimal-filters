import sys
from enumopt import *
from kill_ind_lib import Lib
n=4; lib=Lib(n)
def sh(S): return ''.join(str(i) for i in range(n) if S>>i&1)
for k in [8,9,10,11]:
    for ch in enum_covers(n,dels(n),k,3000):
        fam=lib.downclose([frozenset(c) for c in ch]); mx=lib.maxel(fam)
        info=[]
        for y in range(n):
            A,B,a,b=lib.AB(fam,mx,y); info.append((len(A&B),a,b))
        if min(o for o,_,_ in info)>0:
            print('m',len(mx),'(O,a,b) per y',info)
            print('  ',sorted(['<'.join(sh(S) for S in sorted(K,key=lambda S:bin(S).count('1'))) for K in mx],key=len))
