import random,itertools,sys
from r1 import minsim
random.seed(int(sys.argv[1]))
def chi(n,E):
    for k in range(1,n+1):
        for c in itertools.product(range(k),repeat=n):
            if all(c[i]!=c[j] for i,j in E): return k
bad=0
for it in range(int(sys.argv[2])):
    n=random.randint(2,5); E=[(i,j) for i in range(n) for j in range(i+1,n) if random.random()<0.6]
    for model in ('dir','undir'):
        tr={}; col={'r':{'+'}}
        def beam(a,l,b):
            tr.setdefault((a,l),set()).add(b)
            tr.setdefault((b,l+'~' if model=='dir' else l),set()).add(a)
        for i in range(n): col[('u',i)]={'-'}; beam('r','x%d'%i,('u',i))
        for (i,j) in E:
            col[('L',i,j,i)]={'+'}; col[('L',i,j,j)]={'-'}
            beam(('u',i),'y%d_%d'%(i,j),('L',i,j,i)); beam(('u',j),'y%d_%d'%(i,j),('L',i,j,j))
        labs=set(l for (_,l) in tr)
        m,_=minsim(['r'],tr,sorted(labs),col,['+','-'],set(),kmax=7)
        ok = m==chi(n,E)+1; bad+= not ok
        print(n,E,model,m,chi(n,E)+1,'OK' if ok else 'BAD')
print('bad',bad)
