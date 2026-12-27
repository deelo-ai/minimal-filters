import sys,time,itertools
from mu import *
from fam import two,idc
def poi_gens(n):
    # all rank n-1 order-preserving partial injections (domain V-i, image V-j)
    g=[]
    for i in range(n):
        for j in range(n):
            dom=[a for a in range(n) if a!=i]; im=[a for a in range(n) if a!=j]
            f=[-1]*n
            for a,b in zip(dom,im): f[a]=b
            g.append(pinj(f))
    return g
def popi_gens(n):
    a=[(i+1)%n for i in range(n)]; b=[-1,0]+list(range(2,n)); return [pinj(a),pinj(b)]
def pid_gens(n):
    return [pinj([a if a!=i else -1 for a in range(n)]) for i in range(n)]
if __name__=='__main__':
    which=sys.argv[1]; cm=sys.argv[2]
    for n in range(2,int(sys.argv[3])+1):
        L={'poi':poi_gens,'popi':popi_gens,'pid':pid_gens}[which](n)
        cols=two(n) if cm=='2c' else idc(n)
        t=time.time(); m=minimum(n,L,(1<<n)-1,cols,lo=1)
        print(which,cm,n,m,'%.1fs'%(time.time()-t),flush=True)
