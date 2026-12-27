import sys
from enumopt import *
def bmatching(adj,nleft,nright,cap):
    load=[0]*nright; assign=[None]*nleft; owners=[[] for _ in range(nright)]
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if load[v]<cap:
                load[v]+=1; owners[v].append(u); assign[u]=v; return True
            for w in list(owners[v]):
                if aug(w,seen):
                    owners[v].remove(w); owners[v].append(u); assign[u]=v; return True
        return False
    return sum(1 for u in range(nleft) if aug(u,set()))
if __name__=='__main__':
    n=int(sys.argv[1]); k=int(sys.argv[2]); maxsol=int(sys.argv[3])
    FULL=(1<<n)-1
    sols=enum_covers(n,dels(n),k,maxsol)
    fails=0
    for ch in sols:
        mx=[set(c) for c in ch]
        sets=list(range(1,FULL+1))
        adj=[[i for i,K in enumerate(mx) if S in K] for S in sets]
        if bmatching(adj,len(sets),len(mx),2)<len(sets): fails+=1
    print('covers',len(sols),'cap-2 failures',fails)
