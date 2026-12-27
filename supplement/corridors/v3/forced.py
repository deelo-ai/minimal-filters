# minimum #maximal elements when G is forced to contain all 2-chains {x}<{x,y}
import sys,time
from mu import *
from fam import G,U,idc,two
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def solve_forced(n,letters,cols,k):
    R,bad,fams=build(n,letters,(1<<n)-1,cols)
    fs=set(fams); N=len(fams)
    X={K:i+1 for i,K in enumerate(fams)}; Mx={K:N+i+1 for i,K in enumerate(fams)}
    cl=[[X[frozenset([(1<<n)-1])]]]
    for x in range(n):
        for y in range(n):
            if x!=y:
                K=frozenset([1<<x,(1<<x)|(1<<y)])
                cl.append([X[K]])
    for K in fams:
        if len(K)>1:
            for S in K: cl.append([-X[K],X[K-{S}]])
        for L in letters:
            img=frozenset(z for z in (post(L,S) for S in K) if z)
            if img and img!=K:
                cl.append([-X[K],X[img]] if img in fs else [-X[K]])
        ext_=[X[K|{S}] for S in R if S not in K and (K|{S}) in fs]
        cl.append([-X[K],Mx[K]]+ext_)
    card=CardEnc.atmost([Mx[K] for K in fams],bound=k,top_id=2*N,encoding=EncType.seqcounter)
    with Solver(name='cadical153',bootstrap_with=cl+card.clauses) as s: return s.solve()
which=sys.argv[1]; n=int(sys.argv[2])
L={'G':G,'U':U}[which](n)
k=2**n-1
t=time.time(); print(which,n,'forced x<xy, k=2^n-1:', 'SAT' if solve_forced(n,L,two(n),k) else 'UNSAT', '%.1fs'%(time.time()-t))
lo=2**n-1
while not solve_forced(n,L,two(n),lo): lo+=1
print('min with forcing',lo)
