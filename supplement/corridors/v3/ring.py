import sys,time
from mu import *
from fam import two,idc
from models import models
if __name__=='__main__':
    which=sys.argv[1]; cm=sys.argv[2]
    for n in range(2,int(sys.argv[3])+1):
        L=models(n)[which]
        cols=two(n) if cm=='2c' else idc(n)
        t=time.time(); m=minimum(n,L,(1<<n)-1,cols,lo=1)
        print(which,cm,n,m,'%.1fs'%(time.time()-t),flush=True)
