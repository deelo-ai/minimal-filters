import sys,random
from fn import *
from binr import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); m=int(sys.argv[3]); npr=int(sys.argv[4])
rng=random.Random(seed)
for it in range(N):
    fam=random_family(m,rng,rng.choice([0.3,0.6]))
    for merged in (False,True):
        V0,E=build_FN(m,npr,min_layered_dfa(fam,m),merged)
        V0,E2,col=Cii(V0,E)
        spineG={v for v in col if (isinstance(v,tuple) and v[0] in ('clk','lam','c'))}|{'o0','o1','O0','O1'}
        resG,outG=explore(V0,E2)
        assert all(len([v for v in c if v in spineG])==1 for w,c in resG), 'spineG'
        B0,EB,cB,mB=Bin(V0,E2,col,spineG)
        Bf0,EBf,cBf,_=Bin(V0,E2,col,None)
        res,out=explore(B0,EB); resf,outf=explore(Bf0,EBf)
        dres={w:frozenset(c) for w,c in res}; dresf={w:frozenset(c) for w,c in resf}
        assert dres==dresf, 'spec differs'
        PB={v for v in cB if v in ('X',"X'") or v[0] in spineG}
        bad=0
        for w,c in res:
            cols={cB[v] for v in c}; assert len(cols)==1,'notSSO'
            fin=[v for v in c if v in PB]
            if len(fin)!=1 or c[fin[0]]!=1: bad+=1
        li=check_LI(res,out)
        # full Bin with all-final would be ambiguous? check total count >1 somewhere
        amb_full=any(max(c.values())>1 for w,c in resf)
        print(''.join(','.join(''.join(p) for p in fam)),'merged',merged,'|VB|',len(cB),'words',len(res),'spine-bad',bad,'LI',li is None,'fullBin-multirun',amb_full,flush=True)
