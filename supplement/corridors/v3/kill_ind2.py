import random, itertools, sys
from kill_ind_lib import *
n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
lib=Lib(n)
stats={'exists_disjoint':0,'total':0,'rule_any_bottomV_ok':0,'rule_all':0}
for t in range(trials):
    seeds=[lib.randchain() for _ in range(random.randint(0,12))]
    fam=lib.close(seeds); mx=lib.maxel(fam)
    ov={}
    for x in range(n):
        A,B,a,b=lib.AB(fam,mx,x)
        ov[x]=len(A&B)
    stats['total']+=1
    if min(ov.values())==0: stats['exists_disjoint']+=1
    else: print('no disjoint x', ov, len(mx))
    Vch=[K for K in mx if lib.FULL in K]
    bots=[min(K,key=lambda S:bin(S).count('1')) for K in Vch]
    good=[x for x in range(n) if all(B_>>x&1 for B_ in bots)]
    anyb=[x for x in range(n) if any(B_>>x&1 for B_ in bots)]
    if all(ov[x]==0 for x in anyb): stats['rule_any_bottomV_ok']+=1
    if all(ov[x]==0 for x in good): stats['rule_all']+=1
print(stats)
