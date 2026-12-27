import sys
from famgen import families
from kill_ind_lib import Lib
n=int(sys.argv[1]); ks=[int(a) for a in sys.argv[2].split(',')]
lib=Lib(n); FULL=lib.FULL; pc=lambda S: bin(S).count('1')
tot=0; nogood=0; nogood_weak=0
for mx in families(n,150,ks,2000 if n==4 else 300, seed=7):
    mxs=set(mx)
    fam=lib.downclose(mx)
    good=False; goodw=False
    for y in range(n):
        by=1<<y
        univ=[S for S in range(1,FULL+1) if not S&by]
        dely=set(K for K in fam if not any(S&by for S in K))
        maxdel=set(lib.maxin(dely,univ))
        cy=0; cyw=0
        for K in mx:
            L=sorted(K,key=pc)
            if len(L)>=2 and L[-1]==L[-2]|by and not L[-2]&by:
                cyw+=1
                if frozenset(L[:-1]) in maxdel: cy+=1
        if cy==0: good=True
        if cyw==0: goodw=True
    tot+=1
    if not good: nogood+=1
    if not goodw: nogood_weak+=1
print('families',tot,'no y with c_y=0:',nogood,' no y with no top-layer-{y} chain:',nogood_weak)
