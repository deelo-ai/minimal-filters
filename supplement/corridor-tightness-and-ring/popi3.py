import random, sys
from popi import *
sys.setrecursionlimit(100000)
def max_matching(sets, mx):
    adj={S:[i for i,K in enumerate(mx) if S in K] for S in sets}
    match={}
    def aug(S,seen):
        for i in adj[S]:
            if i in seen: continue
            seen.add(i)
            if i not in match or aug(match[i],seen):
                match[i]=S; return True
        return False
    return sum(1 for S in sets if aug(S,set()))
if __name__=='__main__':
    n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    def rc():
        perm=list(range(n)); random.shuffle(perm)
        k=random.randint(2,n)
        cuts=sorted(random.sample(range(1,k+1),random.randint(2,k)))
        return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
    worst=0
    for t in range(T):
        mx=closure_max_popi(n,[rc() for _ in range(random.randint(1,4))])
        sets=list(range(1,1<<n))
        mm=max_matching(sets,mx)
        worst=max(worst,len(sets)-mm)
    print(n,"max deficiency of set->chain matching:",worst)
