import sys, random
from w3 import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); mode=sys.argv[3]
rng=random.Random(seed); random.seed(seed)
stats={}
for it in range(N):
    Y=['a','b']; C=['r','g','b'][:rng.choice([2,3])]
    nv=rng.choice([2,3,3,4]); ne=rng.choice([3,4,5,6]) if mode!='hard' else rng.choice([5,6,7,8])
    V,edges,col=rand_filter(nv,Y,ne,C,rng)
    if mode=='single':
        col={v:{rng.choice(C)} for v in V}
    if mode=='hard': col={v:{rng.choice(C)} for v in V}
    # F with start 0
    trF={}
    for u,y,v in edges: trF.setdefault(u,[]).append((y,v))
    n,E,outs=subset([0],trF,Y,col,C)
    mF=minsim(n,E,outs,Y,C)
    if mF<int(sys.argv[4]): continue
    bF=brute_min(n,E,outs,Y,C,kmax=2)
    assert (bF is None and mF>2) or bF==mF, ('enc',bF,mF)
    models=['dir','und'] if mode!='glob' else ['dir']
    for md in models:
        W=build_world(V,0,Y,edges,col,C,model=md,single=(mode=='single'))
        if mode=='glob':
            G=glob_world(W,C)
            try: n2,E2,o2=subset(G['V0'],G['tr'],G['letters'],G['regions'],C,absorb=(),cap=40000)
            except RuntimeError: print('cap'); continue
            L=G['letters']
        else:
            n2,E2,o2=subset([W['start']],W['tr'],W['letters'],W['regions'],C,absorb=W['absorb'])
            L=W['letters']
        mW=minsim(n2,E2,o2,L,C,kmax=mF+1)
        ok = (mW==mF)
        stats[ok]=stats.get(ok,0)+1
        print(it,md,'regions',len(W['regions']),'cross',W['ncross'],'T',W['T'],'info',n2,'minF',mF,'minW',mW,'OK' if ok else 'MISMATCH',flush=True)
        if not ok: print('F',V,edges,col)
print('summary',stats)
