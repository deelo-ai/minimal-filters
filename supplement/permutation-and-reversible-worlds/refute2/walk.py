"""Random-walk stress of revnexp2 D vs world at sizes beyond exact BFS (m up to 6). Also independent
check of Lemma B.1: at every '#' the alive eps set is realised by some pattern of F."""
import sys, random
sys.path.insert(0,'..')
from revnexp2 import *
def hitsP(p,A):  # pattern p agrees with sym on alive tokens
    return all(p[i-1]==e[1] for (i,e) in A)
seed,N,mmax,n=map(int,sys.argv[1:5])
rng=random.Random(seed); bad=0; walks=0
for it in range(N):
    m=rng.randint(3,mmax)
    allp=[''.join(w) for w in itertools.product(SYM,repeat=m)]
    fam=sorted(rng.sample(allp,rng.randint(2,min(10,len(allp)))))
    M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
    Dt,Do,q0,St=build_D(W,S)
    delta=W['delta']; col=W['col']; letters=W['letters']
    pl=[z for z in letters if z.lstrip('~').startswith('P')]
    epsv={}
    for v,name in enumerate(W['V']):
        if name[0]=='eps' and name[3:]==('p',m): epsv[v]=(name[1],name[2])
    for wk in range(300):
        I=frozenset(W['V0']); q=q0
        for step in range(rng.randint(5,60)):
            r=rng.random()
            if r<0.75:
                # choose a letter that keeps lambda alive in pattern part preferentially
                cand=[z for z in pl if any(v in delta[z] for v in I)]
                z=rng.choice(cand) if cand else rng.choice(letters)
            else: z=rng.choice(letters)
            if z=='#':
                A=set(epsv[v] for v in I if v in epsv)
                if A and not any(hitsP(p,A) for p in fam):
                    print('B1 VIOLATION',fam,A); bad+=1
            I=frozenset(delta[z][v] for v in I if v in delta[z]); q=Dt[q][z]
            if not I: break
            C=set().union(*[col[v] for v in I])
            if Do[q] not in C:
                bad+=1; print('SIM FAIL',fam,St[q],I); break
        walks+=1
print('seed',seed,'instances',N,'walks',walks,'bad',bad)
