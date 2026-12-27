import sys,random,time
from core import *; from cons import *
seed=int(sys.argv[1]); T=int(sys.argv[2]); rng=random.Random(seed)
bad=0; stats={'sat':0,'unsat':0}
for t in range(T):
    N=rng.randint(1,4); M=rng.randint(1,9)
    cl=rand_cnf(N,M,rng)
    s=sat(N,cl); stats['sat' if s else 'unsat']+=1
    F=thm3(N,cl)
    a1=has_sim(F,1); a2=has_sim(F,2)
    if a1 or a2!=s: bad+=1; print('THM3 FAIL',N,cl,a1,a2,s)
    G=thm5(N,cl)
    b2=has_sim(G,2); b3=has_sim(G,3)
    if b2 or b3!=s: bad+=1; print('THM5 FAIL',N,cl,b2,b3,s)
    P=pad(F)
    if has_sim(P,2) or has_sim(P,3)!=s: bad+=1; print('PAD FAIL',N,cl)
    K=k1(N,cl)
    if has_sim(K,1)!=(not s): bad+=1; print('K1 FAIL',N,cl)
print('thm3/thm5/pad/k1',T,'trials bad',bad,stats)
