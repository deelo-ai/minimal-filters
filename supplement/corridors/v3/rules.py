import sys
from enumopt import *
from kill_ind_lib import Lib
n=int(sys.argv[1]); ks=[int(a) for a in sys.argv[2].split(',')]; maxsol=int(sys.argv[3])
lib=Lib(n); FULL=lib.FULL
pc=lambda S: bin(S).count('1')
rules={}
def feats(mx,y):
    by=1<<y
    toplay=0; botsing=0; lastin=0; firstin=0; entry=0; alone_entry=0
    for K in mx:
        L=sorted(K,key=pc)
        layers=[L[0]]+[L[i]&~L[i-1] for i in range(1,len(L))]
        for i,l in enumerate(layers):
            if l&by:
                entry+=i
                if l==by: alone_entry+=1
                if i==len(layers)-1 and len(L)>1: lastin+=1
                if i==0: firstin+=1
        if layers[-1]==by and len(L)>1: toplay+=1
        if L[0]==by: botsing+=1
    return dict(toplay=toplay,botsing=botsing,lastin=lastin,firstin=firstin,alone_entry=alone_entry,
                singmax=int(frozenset([by]) in set(mx)))
fails={}
cnt=0
for k in ks:
    for ch in enum_covers(n,dels(n),k,maxsol):
        fam=lib.downclose([frozenset(c) for c in ch]); mx=lib.maxel(fam); m=len(mx)
        good=[]; F=[]
        for y in range(n):
            A,B,a,b=lib.AB(fam,mx,y)
            if m>=a+b: good.append(y)
            F.append(feats(mx,y))
        cnt+=1
        for key in F[0]:
            for sgn in (1,-1):
                best=min(range(n),key=lambda y:sgn*F[y][key])
                val=sgn*F[best][key]
                cands=[y for y in range(n) if sgn*F[y][key]==val]
                ok=all(y in good for y in cands)
                fails[(key,sgn)]=fails.get((key,sgn),0)+(0 if ok else 1)
print(cnt); 
for k,v in sorted(fails.items(),key=lambda t:t[1]): print(k,v)
