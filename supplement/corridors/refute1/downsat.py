# Independent exact solver: down-closed family formulation.
# x_K for every candidate family K (pairwise-compatible, common colour), G={K: x_K} must be
# down-closed, closed under every letter, contain {V0}; m_K forced for maximal K; sum m_K <= k.
import sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from filters import *
def incompatible(F,R):
    n,Ls,V0,c=F
    idx={S:i for i,S in enumerate(R)}
    bad=set()
    changed=True
    pairs=[(S,T) for S in R for T in R if S!=T]
    for (S,T) in pairs:
        if not (cols(F,S)&cols(F,T)): bad.add(frozenset((S,T)))
    while changed:  # naive fixpoint
        changed=False
        for (S,T) in pairs:
            p=frozenset((S,T))
            if p in bad: continue
            for L in Ls:
                A,B=post(L,S),post(L,T)
                if A and B and A!=B and frozenset((A,B)) in bad:
                    bad.add(p); changed=True; break
    return bad
def solve(F,k):
    R=reach(F); bad=incompatible(F,R)
    fams=[]
    def ext(cur,cc,j0):
        for j in range(j0,len(R)):
            S=R[j]; c2=cc&cols(F,S)
            if c2 and all(frozenset((S,T)) not in bad for T in cur):
                nf=cur+[S]; fams.append(frozenset(nf)); ext(nf,c2,j+1)
    ext([],set().union(*F[3]),0)
    fs=set(fams)
    X={K:i+1 for i,K in enumerate(fams)}; N=len(fams); M={K:N+i+1 for i,K in enumerate(fams)}
    cl=[[X[frozenset([R[0]])]]]
    for K in fams:
        if len(K)>1:
            for S in K: cl.append([-X[K],X[K-{S}]])
        for L in F[1]:
            img=frozenset(x for x in (post(L,S) for S in K) if x)
            if img and img!=K:
                if img in fs: cl.append([-X[K],X[img]])
                else: cl.append([-X[K]])  # image not a candidate -> K impossible
        ext_=[X[K|{S}] for S in R if S not in K and (K|{S}) in fs]
        cl.append([-X[K],M[K]]+ext_)
    card=CardEnc.atmost([M[K] for K in fams],bound=k,top_id=2*N,encoding=EncType.seqcounter)
    with Solver(name='glucose4',bootstrap_with=cl+card.clauses) as s:
        return s.solve(), len(R), N
if __name__=='__main__':
    name=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; ks=[int(a) for a in sys.argv[4].split(',')]
    F={'U':lambda:U(n,cm),'G':lambda:G(n,cm),'Wp':lambda:Wp(n,cm),'K':lambda:Kill(n)}[name]()
    for k in ks:
        t0=time.time(); r=solve(F,k)
        print(name,n,cm,'k=%d'%k,'SAT' if r[0] else 'UNSAT','reach=%d fams=%d'%(r[1],r[2]),'%.1fs'%(time.time()-t0),flush=True)
