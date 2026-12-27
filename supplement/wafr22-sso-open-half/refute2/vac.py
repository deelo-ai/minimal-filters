"""sso_L vacuity: for a spec with singleton colour sets, every R1-valid G (inclusion+compat) is sso_L.
Random small specs and random small NFAs; count R1-valid G that are not sso_L (expected 0, by the 2-line argument)."""
import random,sys
from mycheck import valid
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); cnt={}
for _ in range(N):
    n=rng.randint(1,4); L=rng.randint(1,2); C=rng.randint(1,3)
    d={(q,a):rng.randrange(n) for q in range(n) for a in range(L) if rng.random()<0.7}
    F=dict(n=n,L=L,C=C,d=d,col=[{rng.randrange(C)} for q in range(n)],q0=0)
    k=rng.randint(1,4)
    G=dict(k=k,col=[rng.randrange(C) for u in range(k)],init=[u for u in range(k) if rng.random()<0.5] or [0],
           E={(u,a):{v for v in range(k) if rng.random()<0.4} for u in range(k) for a in range(L)})
    inc,comp,ssoL,strict,_=valid(F,G)
    key=(inc and comp, ssoL); cnt[key]=cnt.get(key,0)+1
print(cnt)
