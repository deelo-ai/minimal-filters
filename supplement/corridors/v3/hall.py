import random, sys
from kill_ind_lib import *
def matching(adj, nleft):
    match={}
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen):
                match[v]=u; return True
        return False
    return sum(1 for u in range(nleft) if aug(u,set()))
if __name__=="__main__":
    n=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3]); random.seed(seed)
    lib=Lib(n); fails=0; tot=0; famfail=0
    for t in range(trials):
        seeds=[lib.randchain() for _ in range(random.randint(0,14))]
        fam=lib.close(seeds); mx=lib.maxel(fam)
        anyfail=False
        for x in range(n):
            bx=1<<x
            Ts=[T for T in range(0,lib.FULL+1) if not T&bx]
            adj=[]
            for T in Ts:
                adj.append([i for i,K in enumerate(mx) if (T in K) or ((T|bx) in K)])
            mm=matching(adj,len(Ts)); tot+=1
            if mm<len(Ts): fails+=1; anyfail=True
        if anyfail and all(True for _ in [0]): famfail+=1
    print('x-tests',tot,'hall failures',fails,'families with some failing x',famfail)
    