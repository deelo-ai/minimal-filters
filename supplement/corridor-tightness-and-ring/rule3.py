import sys,pickle,random
from ab import AB
from rbad import rbad
from lib import closure_max
def good(n,mx,y): return len(mx)>=sum(len(z) for z in AB(mx,y))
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
f1=f2=f3=0
for mx in fams:
    bc=[sum(1 for K in mx if K[0]>>y&1) for y in range(n)]
    M=max(bc); ys=[y for y in range(n) if bc[y]==M]
    if not all(good(n,mx,y) for y in ys): f1+=1
    if not any(good(n,mx,y) for y in ys): f2+=1
    if not any(rbad(mx,y)[2]==0 for y in ys): f3+=1
print(n,len(fams),"maxbot: not all good",f1,"none good",f2,"none with r=0",f3)
