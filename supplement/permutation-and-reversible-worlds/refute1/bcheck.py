import sys, random
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
from pcount import Pmax
seed,N,m,n=map(int,sys.argv[1:5]); rng=random.Random(seed); bad=0; viol=0
for it in range(N):
    fam=random_family(rng,m,8); M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
    # use a random (not first) optimal hitting set order to vary choice()
    rng.shuffle(S)
    Dt,Do,q0,st=build_D(W,S)
    ok,npairs,_=check_simulator(Dt,Do,q0,W['V0'],W['delta'],W['letters'],W['col'])
    T=2**(n+1)-1; P=len(st)-h*T; pm=Pmax(m,len(W['eps']),n)
    bad+= not ok; viol+= P>pm
    print(fam,h,'ok',ok,'P',P,'Pmax',pm,flush=True)
print('SUMMARY bad',bad,'P>Pmax',viol)
