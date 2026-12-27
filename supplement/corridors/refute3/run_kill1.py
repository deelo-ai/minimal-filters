import sys, time
from cover import solve, validate
n=int(sys.argv[1]); full=(1<<n)-1
L=[[ (1<<v) if D>>v&1 else 0 for v in range(n)] for D in [full ^ (1<<x) for x in range(n)]]
col=[1<<v for v in range(n)]
for k in [int(x) for x in sys.argv[2:]]:
    t=time.time(); res,nr,nc,ch=solve(L,full,col,n,k)
    v=validate(L,full,col,n,ch) if res else None
    print('kill',n,'k=',k,'reach',nr,'cands',nc,'SAT' if res else 'UNSAT','valid' if v else '','%.1fs'%(time.time()-t),flush=True)
