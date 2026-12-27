import random, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n); fails={'map1':0,'map2':0}; tot=0
def pc(S): return bin(S).count('1')
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,14))]
    fam=lib.close(seeds); mx=lib.maxel(fam)
    for x in range(n):
        bx=1<<x; tot+=1
        Ts=set(T for T in range(0,lib.FULL+1) if not T&bx)
        im1=set(max(K)&~bx for K in mx)  # top = max by value? need by size
        im1=set(max(K,key=pc)&~bx for K in mx)
        im2=set()
        for K in mx:
            top=max(K,key=pc)
            if top&bx:
                Sx=min([S for S in K if S&bx],key=pc); im2.add(Sx&~bx)
            else: im2.add(top)
        if im1!=Ts: fails['map1']+=1
        if im2!=Ts: fails['map2']+=1
print(tot,fails)
