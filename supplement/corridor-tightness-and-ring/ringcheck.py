# check the counting facts F1-F3 and bounds A(h), B(h) on random POPI-closed chain families
import random, sys
from math import comb
from popi import closure_max_popi
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
pc=lambda S: bin(S).count('1')
def rc():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(1,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
viol=0; hs={}
for t in range(T):
    mx=closure_max_popi(n,[rc() for _ in range(random.randint(1,3))])
    mx=[sorted(K,key=pc) for K in mx]
    h=max([pc(S) for K in mx for S in K[:-1]],default=0)
    hs[h]=hs.get(h,0)+1
    c={S:sum(1 for K in mx if S in K) for S in range(1,1<<n)}
    # F2 consequence: c(W) >= |W| for 2<=|W|<=h+1
    f2=all(c[W]>=pc(W) for W in c if 2<=pc(W)<=h+1)
    # F3: sets of size >= h+1 are tops of every maximal chain containing them
    f3=all(K[-1]==S for K in mx for S in K if pc(S)>=h+1)
    if h==0: A=B=2**n-1
    else:
        A=sum(comb(n,k) for k in range(h+2,n+1))+(h+1)*comb(n,h+1)
        B=max(k*comb(n,k) for k in range(2,h+2))
    ok = f2 and f3 and len(mx)>=max(A,B) and len(mx)>=2**n-1
    if not ok: viol+=1; print("VIOLATION",h,len(mx),A,B,f2,f3)
print(f"n={n}: {T} random POPI-closed families, h-distribution {dict(sorted(hs.items()))}, violations {viol}")
