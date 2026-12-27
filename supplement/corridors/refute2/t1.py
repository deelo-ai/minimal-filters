import sys,time
from dsat import *
from filters import *
n=int(sys.argv[1]); name=sys.argv[2]; cols=sys.argv[3]; k=int(sys.argv[4])
L={'U':U,'G':G,'Wp':Wp,'kill':kill}[name](n)
col={'two':two,'id':ident}[cols](n) if cols in('two','id') else eval(cols)
t=time.time()
print(name,n,cols,'k=',k,'SAT' if solve(L,(1<<n)-1,col,k) else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
