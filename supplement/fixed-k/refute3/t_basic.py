import sys,random,time
from core import *; from cons import *
seed=int(sys.argv[1]); trials=int(sys.argv[2]); rng=random.Random(seed)
bad=0; stats={}
t0=time.time()
for it in range(trials):
    N=rng.randint(1,4); M=rng.randint(1,9); cl=rand_cnf(N,M,rng)
    s=sat_bf(N,cl)
    F=thm3_filter(N,cl); a=sat_le(F,2); a1=sat_le(F,1)
    Fp=pad(F); b=sat_le(Fp,3); b2=sat_le(Fp,2)
    G=thm5_filter(N,cl); c=sat_le(G,3); c2=sat_le(G,2)
    K1=k1filter(N,cl); d=sat_le(K1,1)
    if N<=2 and len(F.Y)<=5:
        if brute_le(F,2)!=a: print("BRUTE MISMATCH thm3",cl); bad+=1
    ok=(a==s and not a1 and b==s and not b2 and c==s and not c2 and d==(not s))
    if not ok: bad+=1; print("FAIL",N,cl,s,a,a1,b,b2,c,c2,d)
    stats[s]=stats.get(s,0)+1
print("trials",trials,"bad",bad,"sat/unsat",stats,"%.1fs"%(time.time()-t0))
