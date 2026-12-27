# Theorem 3 check: W_glob = W + lobby O (loops on all Lambda), gate (O,'G',iota); all regions initial. dir model.
import random,sys
from r1 import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); n=int(sys.argv[3])
random.seed(seed)
Y=['a','b']; C=['0','1']
done=bad=0; tries=0
while done<N and tries<500:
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
    if mF<2: continue
    V0,tr,signed,col,closets,_,T=build_world(V,0,Y,E,colour,C,'dir')
    if len(col)>60: continue
    tr={k:set(v) for k,v in tr.items()}
    O=('lobby',)
    lam=[s for s in signed if not s.endswith('~')]
    for l in lam:
        tr.setdefault((O,l),set()).add(O); tr.setdefault((O,l+'~'),set()).add(O)
    tr.setdefault((O,'G'),set()).add(('room',0)); tr.setdefault((('room',0),'G~'),set()).add(O)
    col[O]=set(C)
    letters=signed+['G','G~']
    try:
        mW,ns=minsim(list(col.keys()),tr,letters,col,C,set(),kmax=6)
    except RuntimeError as e:
        print('skip big'); continue
    done+=1
    if mW!=mF: bad+=1
    print('regions',len(col),'minF',mF,'minWglob',mW,'states',ns,'OK' if mW==mF else 'MISMATCH',flush=True)
print('checks',done,'mismatches',bad)
