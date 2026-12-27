import sys,time,itertools
from mu import *
from fam import two,idc
def rank_n1_gens(n):
    g=[]
    for i in range(n):
        for j in range(n):
            dom=[a for a in range(n) if a!=i]; im=[a for a in range(n) if a!=j]
            for p in itertools.permutations(im):
                f=[-1]*n
                for a,b in zip(dom,p): f[a]=b
                g.append(pinj(f))
    return g
if __name__=="__main__":
 for n in range(2,int(sys.argv[1])+1):
     L=rank_n1_gens(n)
     for cm in ('id','2c'):
         cols=two(n) if cm=='2c' else idc(n)
         t=time.time(); m=minimum(n,L,(1<<n)-1,cols,lo=1)
         print('I_n minus S_n',cm,n,m,'%.1fs'%(time.time()-t),flush=True)
