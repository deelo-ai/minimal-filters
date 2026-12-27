import sys, time, itertools
from lib import *; from fn import *
m,n=int(sys.argv[1]),int(sys.argv[2]); fam=sys.argv[3].split(','); T=2**(n+1)-1; Pm=(3**(m+1)-1)//2
F,ids=build(fam,m,n); order,tr=det(F); h=hnum(fam,m); t=time.time()
print(fam,'h',h,'T',T,'Pmax',Pm,'cells',len(order),flush=True)
print('SAT(hT+2)=',sim_sat(F,h*T+2),'%.1fs'%(time.time()-t),flush=True)
