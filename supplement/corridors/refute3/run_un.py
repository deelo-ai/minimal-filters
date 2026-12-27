import sys, time
from direct import solve
def U(n):
    a=[1<<((i+1)%n) for i in range(n)]
    b=[1<<(1 if i==0 else 0 if i==1 else i) for i in range(n)]
    d=[0]+[1<<i for i in range(1,n)]
    return [a,b,d]
def G(n):
    a=[1<<((i+1)%n) for i in range(n)]
    b=[0,1]+[1<<i for i in range(2,n)]
    return [a,b]
if __name__=="__main__":
  fam=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; ks=[int(x) for x in sys.argv[4:]]
  L={'U':U,'G':G}[fam](n); full=(1<<n)-1
  col=[1<<v for v in range(n)] if cm=='id' else [1]+[2]*(n-1)
  for k in ks:
      t=time.time(); res,nr=solve(L,full,col,n,k)
      print(fam,n,cm,'k=',k,'reach',nr,'SAT' if res else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
