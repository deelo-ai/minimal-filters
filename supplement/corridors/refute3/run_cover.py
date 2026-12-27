import sys, time
from cover import solve, validate
from run_un import U, G
fam=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; ks=[int(x) for x in sys.argv[4:]]
L={'U':U,'G':G}[fam](n); full=(1<<n)-1
col=[1<<v for v in range(n)] if cm=='id' else [1]+[2]*(n-1)
for k in ks:
    t=time.time(); res,nr,nc,ch=solve(L,full,col,n,k)
    v = validate(L,full,col,n,ch) if res else None
    print(fam,n,cm,'k=',k,'reach',nr,'cands',nc,'SAT' if res else 'UNSAT','valid' if v else '', '%.1fs'%(time.time()-t),flush=True)
