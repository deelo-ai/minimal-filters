import sys, random
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '../code'))
import n1gen as G
rng=random.Random(int(sys.argv[1])); bad=0; tot=0
for it in range(int(sys.argv[2])):
    n=rng.choice([1,2]); inst=G.rand_inst(rng,n,4); fam=list(G.family_semantic(inst))
    addrs=list(G.addresses(inst)); A=len(addrs)
    pts=[]
    for (x,y,k),a in addrs:
        act=inst.blk(x%2,y%2,k)
        for w in ('110','001','111'):
            pts.append(a+''.join(w if i==act else '111' for i in range(4*inst.b)))
    # independent membership test
    hit=lambda p: any(all(c=='*' or c==s_ for c,s_ in zip(p,s)) for s in pts)
    miss=[p for p in fam if not hit(p)]
    tot+=1
    if miss or len(pts)!=3*A: bad+=1; print('MISS',len(miss))
    # disjoint packing of 2A patterns: check pairwise disjoint
print('instances',tot,'bad',bad)
