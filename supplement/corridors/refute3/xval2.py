import random, sys
import direct, cover
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); mism=0; hist={}
for it in range(N):
    n=random.choice([3,3,4]); ny=random.choice([1,2,3])
    L=[[(1<<random.randrange(n)) if random.random()<0.7 else random.randrange(1<<n) for v in range(n)] for y in range(ny)]
    V0=random.randrange(1,1<<n)
    ncol=random.choice([2,3])
    col=[1<<random.randrange(ncol) for v in range(n)]; V0=(1<<n)-1 if random.random()<0.6 else V0
    R=direct.reach(L,V0,n)
    a=next(k for k in range(1,len(R)+1) if direct.solve(L,V0,col,n,k)[0])
    b=next(k for k in range(1,len(R)+1) if cover.solve(L,V0,col,n,k)[0])
    hist[a]=hist.get(a,0)+1
    if a!=b: mism+=1; print('MISMATCH',n,L,V0,col,a,b)
print('mismatches',mism,'hist',sorted(hist.items()))
