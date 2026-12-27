import sys,pickle,random
from ab import AB
from lib import closure_max
def good(n,mx,y): return len(mx)>=sum(len(z) for z in AB(mx,y))
def rules(n,mx):
    FULL=(1<<n)-1
    r={}
    Vch=[K for K in mx if K[-1]==FULL]
    r['R1 some y in bot of a V-chain']=any(good(n,mx,y) for K in Vch for y in range(n) if K[0]>>y&1)
    r['R1all every y in bot of every V-chain']=all(good(n,mx,y) for K in Vch for y in range(n) if K[0]>>y&1)
    return r
if __name__=='__main__':
    n=int(sys.argv[1])
    if sys.argv[2].endswith('.pkl'): fams=pickle.load(open(sys.argv[2],'rb'))
    else:
        random.seed(int(sys.argv[3])); fams=[]
        def rc():
            perm=list(range(n)); random.shuffle(perm)
            k=random.randint(1,n)
            cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
            return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
        for t in range(int(sys.argv[2])): fams.append(closure_max(n,[rc() for _ in range(random.randint(1,30))]))
    tot={}
    for mx in fams:
        for k,v in rules(n,mx).items(): tot[k]=tot.get(k,0)+(0 if v else 1)
    print(n,len(fams),"failures:",tot)
