import sys,random
from core import *; from cons import *; from comp import *
rng=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); bad=0; st={}
for t in range(T):
    N=rng.randint(1,3); M=rng.randint(1,6); cl=rand_cnf(N,M,rng)
    s=sat(N,cl); st[s]=st.get(s,0)+1
    F=thm3(N,cl)
    Ft,r,_=compress(F,lambda n,r: small_cf(n,r,rng))
    Fm=pad(merge(Ft))
    a=has_sim(Fm,2); b=has_sim(Fm,3)
    if a or b!=s: bad+=1; print('FAIL',N,cl,a,b,s)
print('pipeline thm3->compress->merge->pad',T,'bad',bad,st,'last |V~|',len(Ft[2]),'r',r)
