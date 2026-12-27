import sys
sys.argv_save=sys.argv
from cons import *
import tcomp as TC
rng=random.Random(int(sys.argv_save[1])); cnt=[0,0]; mx=0
for t in range(int(sys.argv_save[2])):
    N=rng.randint(1,3); cl=rand_cnf(N,rng.randint(1,3*N),rng); s=cnf_sat(N,cl)
    F=thm3(N,cl); Ft,kap,r=TC.compress(F,rng)
    assert sim_exists(Ft,2)==s and not sim_exists(Ft,1); cnt[s]+=1; mx=max(mx,len(Ft['col']))
print('pipeline ok',cnt,'max|V~|',mx)
