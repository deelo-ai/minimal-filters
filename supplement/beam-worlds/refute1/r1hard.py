import random,sys
from r1 import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); n=int(sys.argv[3])
random.seed(seed)
Y=['a','b']; C=['0','1','2']
bad=done=0; tries=0
while done<N and tries<2000:
    tries+=1
    V=list(range(n)); E=[]
    for u in V:
        for y in Y:
            for v in V:
                if random.random()<0.3: E.append((u,y,v))
    colour={v:{random.choice(C)} for v in V}
    trans={}
    for (u,y,v) in E: trans.setdefault((u,y),set()).add(v)
    mF,_=minsim([0],trans,Y,colour,C)
    if mF<3: continue
    for model in ('dir','undir'):
        try:
            W=build_world(V,0,Y,E,colour,C,model)
            mW,ns=minsim(W[0],W[1],W[2],W[3],C,W[4])
        except RuntimeError: continue
        done+=1
        if mW!=mF: bad+=1
        print(model,len(E),'T',W[6],'minF',mF,'minW',mW,'states',ns,'OK' if mW==mF else 'MISMATCH',flush=True)
print('checks',done,'mismatches',bad)
