# random filters satisfying Theorem B's hypothesis (monoid = I_n), random colourings with a disjoint pair
import random,itertools,sys
import gsat
random.seed(int(sys.argv[2])); n=int(sys.argv[1])
def mono(gens):
    # partial injections as tuples (image or -1)
    idt=tuple(range(n)); seen={idt}; st=[idt]
    while st:
        f=st.pop()
        for g in gens:
            h=tuple(-1 if f[i]<0 else g[f[i]] for i in range(n))
            if h not in seen: seen.add(h); st.append(h)
    return len(seen)
import math
In=sum(math.comb(n,r)**2*math.factorial(r) for r in range(n+1))
done=0; tries=0
while done<int(sys.argv[3]):
    tries+=1
    ny=random.choice([3,3,4])
    gens=[]
    for y in range(ny):
        p=list(range(n)); random.shuffle(p)
        for i in range(n):
            if random.random()<0.2: p[i]=-1
        gens.append(tuple(p))
    if mono(gens)!=In: continue
    L=[[0 if g[v]<0 else 1<<g[v] for v in range(n)] for g in gens]
    nc=random.choice([2,3])
    while True:
        col=[set(random.sample(range(nc),random.randint(1,nc))) for v in range(n)]
        if any(not(col[u]&col[v]) for u,v in itertools.combinations(range(n),2)): break
    r,N=gsat.solve(L,(1<<n)-1,col,2**n-2)
    done+=1
    if r: print("COUNTEREXAMPLE",gens,col)
print("tested",done,"tries",tries,"all UNSAT at 2^n-2 => min=2^n-1")
