import sys,pickle,random
from lib import closure_max
sys.setrecursionlimit(100000)
def deficiency(n,mx,c):
    sets=list(range(1,1<<n))
    slots=[(i,j) for i in range(len(mx)) for j in range(c)]
    adj={S:[i for i,K in enumerate(mx) if S in K] for S in sets}
    load={i:[] for i in range(len(mx))}
    def aug(S,seen):
        for i in adj[S]:
            if i in seen: continue
            seen.add(i)
            if len(load[i])<c: load[i].append(S); return True
            for T in list(load[i]):
                if aug(T,seen):
                    load[i].remove(T); load[i].append(S); return True
        return False
    return sum(1 for S in sets if not aug(S,set()))
if __name__=='__main__':
    n=int(sys.argv[1]); c=int(sys.argv[3])
    if sys.argv[2].endswith('.pkl'): fams=pickle.load(open(sys.argv[2],'rb'))
    else:
        random.seed(1); fams=[]
        def rc():
            perm=list(range(n)); random.shuffle(perm)
            k=random.randint(1,n)
            cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
            return tuple(sum(1<<perm[i] for i in range(c_)) for c_ in cuts)
        for t in range(int(sys.argv[2])): fams.append(closure_max(n,[rc() for _ in range(random.randint(1,30))]))
    worst=max(deficiency(n,mx,c) for mx in fams)
    print(n,"capacity",c,"worst deficiency",worst,"over",len(fams))
