import random, sys, collections
from csep import *
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
hist=collections.Counter(); bad=0; k1=0; tested=0
while tested<N:
    V=rng.randint(2,8); Y=rng.randint(1,2); F=rand_filter(rng,V,Y,rng.choice([0.15,0.25,0.35]))
    if not is_sso(F) or len({F[3][v] for R in reach_sets(F) for v in R})<2: continue
    tested+=1
    mp=next((k for k in range(1,4) if search(F,k,'pfdm')),'>3')
    for k in range(1,4):
        a=search(F,k,'pfdm'); b=search(F,k,'sep')
        if a!=b:
            if k>=2: bad+=1; print("CE",F,k,a,b)
            else: k1+=1
    hist[mp]+=1
print("tested",tested,"min-pfdm-size histogram",dict(hist),"k>=2 mismatches",bad,"k=1 mismatches",k1)
