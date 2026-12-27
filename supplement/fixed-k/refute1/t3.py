import sys
from cons import *
rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); ag=0;cnt=[0,0]
for t in range(n):
    N=rng.randint(1,5); M=rng.randint(1,4*N)
    cl=rand_cnf(N,M,rng); sat=cnf_sat(N,cl)
    F=thm3(N,cl); m2=sim_exists(F,2); m1=sim_exists(F,1)
    assert not m1
    assert m2==sat,(N,cl)
    Fp=pad(F,0); assert sim_exists(Fp,3)==sat and not sim_exists(Fp,2)
    F5=thm5(N,cl); assert sim_exists(F5,3)==sat and not sim_exists(F5,2),(N,cl)
    cnt[sat]+=1
print('thm3/pad/thm5 ok',cnt)
