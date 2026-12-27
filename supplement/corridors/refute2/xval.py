import random,sys
import dsat,gsat
random.seed(int(sys.argv[1])); mism=0; hist={}
for it in range(int(sys.argv[2])):
    n=random.choice([2,3,3,4]); ny=random.choice([1,2,3])
    L=[[random.choice([0]+[random.randrange(1,1<<n)]*2) if random.random()<0.5 else (1<<random.randrange(n)) for v in range(n)] for y in range(ny)]
    V0=random.randrange(1,1<<n); nc=random.choice([2,3])
    col=[set(random.sample(range(nc),random.choice([1,1,2]))) for v in range(n)]
    R=dsat.reach(L,V0)
    if len(R)>9: continue
    m1=dsat.minimum(L,V0,col)
    m2=1
    while not gsat.solve(L,V0,col,m2)[0]: m2+=1
    hist[m1]=hist.get(m1,0)+1
    if m1!=m2: mism+=1; print("MISMATCH",L,V0,col,m1,m2)
print("mismatches",mism,"hist",sorted(hist.items()))
