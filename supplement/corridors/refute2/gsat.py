"""Independent exact solver #2: min(F) = min #maximal elements of a family G of 'blocks'
(sets of reachable belief states) that is down-closed, contains {V0}, closed under every letter,
and whose members all have a common colour. Candidates = cliques of the (exactly computed)
compatibility graph having a common colour."""
import sys, time, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from dsat import post, reach, colours

def incompat(R, letters, col):
    C={S:colours(S,col) for S in R}
    bad=set()
    pairs=[(S,T) for S,T in itertools.combinations(R,2)]
    # forward reachability fixpoint: (S,T) bad if disjoint colours or some letter leads to bad pair
    succ={}
    for S,T in pairs:
        succ[(S,T)]=[]
        for row in letters:
            A,B=post(S,row),post(T,row)
            if A and B:
                if A==B: continue
                succ[(S,T)].append((min(A,B),max(A,B)))
        if not (C[S]&C[T]): bad.add((S,T))
    changed=True
    while changed:
        changed=False
        for p in pairs:
            if p not in bad and any(q in bad for q in succ[p]):
                bad.add(p); changed=True
    return bad

def candidates(R, letters, col):
    bad=incompat(R,letters,col)
    ok=lambda S,T: (min(S,T),max(S,T)) not in bad
    C={S:colours(S,col) for S in R}
    out=[]
    def rec(cur, cc, start):
        out.append(tuple(cur))
        for i in range(start,len(R)):
            S=R[i]
            if all(ok(S,T) for T in cur):
                nc=cc&C[S]
                if nc: rec(cur+[S], nc, i+1)
    for i,S in enumerate(R):
        rec([S], C[S], i+1)
    return out

def solve(letters,V0,col,k):
    R=reach(letters,V0)
    cands=candidates(R,letters,col)
    X={K:i+1 for i,K in enumerate(cands)}; N=len(cands)
    M={K:N+i+1 for i,K in enumerate(cands)}
    cl=[[X[(V0,)]]]
    for K in cands:
        if len(K)>1:
            for i in range(len(K)): cl.append([-X[K],X[K[:i]+K[i+1:]]])
        for row in letters:
            img=tuple(sorted(set(post(S,row) for S in K)-{0}))
            if not img: continue
            if img in X: cl.append([-X[K],X[img]])
            else: cl.append([-X[K]])
        ext=[]
        for S in R:
            if S in K: continue
            K2=tuple(sorted(K+(S,)))
            if K2 in X: ext.append(X[K2])
        cl.append([-X[K],M[K]]+ext)
    card=CardEnc.atmost([M[K] for K in cands],bound=k,top_id=2*N,encoding=EncType.seqcounter)
    with Solver(name='cadical153',bootstrap_with=cl+card.clauses) as s:
        r=s.solve()
    return r,N

if __name__=="__main__":
    from filters import *
    n=int(sys.argv[1]); name=sys.argv[2]; cols=sys.argv[3]; k=int(sys.argv[4])
    L={'U':U,'G':G,'Wp':Wp,'kill':kill}[name](n)
    col={'two':two,'id':ident}[cols](n) if cols in('two','id') else eval(cols)
    t=time.time(); r,N=solve(L,(1<<n)-1,col,k)
    print(name,n,cols,'k=',k,'cands=',N,'SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
