# Independent exact test "is there a deterministic output-simulator with <= k states?"
# Direct state-assignment encoding (no closed covers): DFA states 0..k-1 with
# transition vars t[q][y][r], output vars o[q][c], and relation x[S][q] (belief S co-reachable with q).
# BFS-canonical symmetry breaking (Ulyantsev-Zakirzyanov-Shalyto style) with 'used' flags for <= k.
import sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc
from filters import *
def solve(F,k,solver='cadical153'):
    n,Ls,V0,c=F; R=reach(F); Y=len(Ls)
    allc=sorted(set().union(*c))
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    t={(q,y,r):nv() for q in range(k) for y in range(Y) for r in range(k)}
    o={(q,cc):nv() for q in range(k) for cc in allc}
    x={(S,q):nv() for S in R for q in range(k)}
    u={q:nv() for q in range(k)}
    cl=[]
    def exactly1(lits):
        cl.append(list(lits))
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): cl.append([-lits[i],-lits[j]])
    for q in range(k):
        for y in range(Y): exactly1([t[q,y,r] for r in range(k)])
        exactly1([o[q,cc] for cc in allc])
    cl.append([u[0]])
    for q in range(k-1): cl.append([-u[q+1],u[q]])
    for j in range(k):
        for i in range(k):
            for y in range(Y):
                cl.append([u[j],-t[i,y,j]])        # no edge into unused
                cl.append([u[i],t[i,y,0]])         # unused states point to 0
    cl.append([x[R[0],0]])
    for S in R:
        CS=cols(F,S)
        for q in range(k):
            cl.append([-x[S,q],u[q]])
            for cc in allc:
                if cc not in CS: cl.append([-x[S,q],-o[q,cc]])
            for y in range(Y):
                T=post(Ls[y],S)
                if T:
                    for r in range(k): cl.append([-x[S,q],-t[q,y,r],x[T,r]])
    # BFS symmetry breaking on used states
    e={(i,j):nv() for i in range(k) for j in range(k)}
    for i in range(k):
        for j in range(k):
            ts=[t[i,y,j] for y in range(Y)]
            cl.append([-e[i,j]]+ts)
            for tt in ts: cl.append([e[i,j],-tt])
    p={(j,i):nv() for j in range(1,k) for i in range(j)}
    for j in range(1,k):
        cl.append([-u[j]]+[p[j,i] for i in range(j)])
        for i in range(j):
            # p[j,i] <-> e[i,j] & u[j] & all i'<i not e[i',j]
            cl.append([-p[j,i],e[i,j]]); cl.append([-p[j,i],u[j]])
            for i2 in range(i): cl.append([-p[j,i],-e[i2,j]])
            cl.append([p[j,i],-e[i,j],-u[j]]+[e[i2,j] for i2 in range(i)])
    for j in range(1,k-1):
        for i in range(j):
            for i2 in range(i):
                cl.append([-p[j,i],-p[j+1,i2]])
    # symbol ordering among siblings
    m={(i,y,j):nv() for i in range(k) for y in range(Y) for j in range(k)}
    for i in range(k):
        for j in range(k):
            for y in range(Y):
                cl.append([-m[i,y,j],t[i,y,j]])
                for y2 in range(y): cl.append([-m[i,y,j],-t[i,y2,j]])
                cl.append([m[i,y,j],-t[i,y,j]]+[t[i,y2,j] for y2 in range(y)])
    for j in range(1,k-1):
        for i in range(j):
            for y in range(Y):
                for y2 in range(y):
                    cl.append([-p[j,i],-p[j+1,i],-m[i,y,j],-m[i,y2,j+1]])
    with Solver(name=solver,bootstrap_with=cl) as s:
        r=s.solve()
        if r:
            mod=set(l for l in s.get_model() if l>0)
            used=[q for q in range(k) if u[q] in mod]
            return True,len(used),(mod,t,o,used,Y)
        return False,None,None
if __name__=='__main__':
    name=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; k=int(sys.argv[4])
    F={'U':lambda:U(n,cm),'G':lambda:G(n,cm),'Wp':lambda:Wp(n,cm),'K':lambda:Kill(n)}[name]()
    t0=time.time(); r=solve(F,k)
    print(name,n,cm,'k=%d'%k,'SAT' if r[0] else 'UNSAT', 'used=%s'%r[1], '%.1fs'%(time.time()-t0),flush=True)
