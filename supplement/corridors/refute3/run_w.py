import sys, time
from cover import solve, validate
def W(n, letters):
    L={}
    L['a']=[1<<((v+1)%n) for v in range(n)]
    L['b']=[2,1]+[1<<v for v in range(2,n)]
    L['c']=[3,0]+[1<<v for v in range(2,n)]
    L['d']=[0]+[1<<v for v in range(1,n)]
    L['e']=[3,0]+[1<<v for v in range(2,n-1)]+[0]
    return [L[x] for x in letters]
n=int(sys.argv[1]); lets=sys.argv[2]; V0=int(sys.argv[3]); cm=sys.argv[4]
col=[1<<v for v in range(n)] if cm=='id' else [1]+[2]*(n-1)
for k in [int(x) for x in sys.argv[5:]]:
    t=time.time(); res,nr,nc,ch=solve(W(n,lets),V0,col,n,k)
    v=validate(W(n,lets),V0,col,n,ch) if res else None
    print('W',n,lets,'V0',V0,cm,'k=',k,'reach',nr,'cands',nc,'SAT' if res else 'UNSAT','valid' if v else '','%.1fs'%(time.time()-t),flush=True)
