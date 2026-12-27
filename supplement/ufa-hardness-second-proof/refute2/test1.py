import sys, random, itertools
from fn import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); mmax=int(sys.argv[3])
rng=random.Random(seed)
stats=dict(ok=0)
for it in range(N):
    m=rng.randint(1,mmax); npr=rng.randint(1,2)
    fam=random_family(m,rng,rng.choice([0.2,0.4,0.7,0.95]))
    kinds=[('min',min_layered_dfa(fam,m),False),('trie',trie_dfa(fam,m),False),('minmerged',min_layered_dfa(fam,m),True)]
    for name,dfa,merged in kinds:
        V0,E=build_FN(m,npr,dfa,merged)
        res,out=explore(V0,E)
        # SSO wrt sinks: no reached set contains both o0,o1
        for w,cnt in res:
            assert not ('o0' in cnt and 'o1' in cnt), ('notSSO',fam,name,w)
            for o in ('o0','o1'):
                if cnt.get(o,0)>1: print('AMBIG',fam,name,w,o,cnt[o]); sys.exit(1)
        li=check_LI(res,out)
        if li: print('LI-FAIL',fam,name,li); sys.exit(1)
        # also: every vertex run count <=1 (consequence of LI)
        for w,cnt in res:
            assert max(cnt.values())==1,(fam,name,w)
    stats['ok']+=1
print('OK',stats,'seed',seed)
