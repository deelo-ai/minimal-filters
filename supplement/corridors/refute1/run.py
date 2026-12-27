import sys,time
from filters import *; from stateassign import solve; from check import verify
name=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; ks=[int(a) for a in sys.argv[4].split(',')]
F={'U':lambda:U(n,cm),'G':lambda:G(n,cm),'Wp':lambda:Wp(n,cm),'K':lambda:Kill(n)}[name]()
for k in ks:
    t0=time.time(); r=solve(F,k)
    v=verify(F,r[2][0],r[2][1],r[2][2],k,r[2][4]) if r[0] else None
    print(name,n,cm,'k=%d'%k,'SAT' if r[0] else 'UNSAT','verified=%s'%v,'%.1fs'%(time.time()-t0),flush=True)
