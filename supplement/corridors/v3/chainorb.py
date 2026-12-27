# Memory-lean exact solver for filters with V0 = V whose letters are partial injections, whose
# compatibility relation is exactly comparability (checked), and which have a rotation letter.
# Blocks = chains of nonempty sets (tuples of bitmasks, increasing).  G is rotation-invariant.
import sys, time
from mu import reach, incompat, post
from fam import G, two, idc
from models import models
from pysat.solvers import Solver
def run(n, L, cols, k, verbose=True):
    t0=time.time(); FULL=(1<<n)-1
    R=reach(n,L,FULL); assert len(R)==FULL, 'need all sets reachable'
    bad=incompat(n,L,cols,R)
    for S in R:
        for T in R:
            if S!=T and (S&T)!=S and (S&T)!=T: assert (S,T) in bad, 'compat != comparability'
            if S!=T and ((S&T)==S or (S&T)==T): assert (S,T) not in bad
    del bad
    # enumerate chains
    chains=[]
    sup={S:[T for T in range(1,FULL+1) if T!=S and (T&S)==S] for S in range(1,FULL+1)}
    def ext(c):
        chains.append(c)
        for T in sup[c[-1]]: ext(c+(T,))
    for S in range(1,FULL+1): ext((S,))
    rot=lambda S: ((S<<1)|(S>>(n-1)))&FULL
    def canon(c):  # canonical sorted tuple
        return tuple(sorted(c, key=lambda S:(bin(S).count('1'),S)))
    # chains are generated increasing by inclusion, so size-sorted order is the natural order
    index={}
    for c in chains: index[c]=None
    orbit_of={}; sizes=[]
    for c in chains:
        if c in orbit_of: continue
        i=len(sizes); m=0; d=c
        while True:
            orbit_of[d]=i; m+=1
            d=tuple(rot(S) for S in d)
            if d==c: break
        sizes.append(m)
    del index
    No=len(sizes)
    if verbose: print('n',n,'chains',len(chains),'orbits',No,'%.1fs'%(time.time()-t0),flush=True)
    X=lambda c: orbit_of[c]+1
    Mv=lambda i: No+i+1
    s=Solver(name='cadical153')
    s.add_clause([X((FULL,))])
    seen_rep=set()
    def norm(fs):  # set of masks -> chain tuple
        return tuple(sorted(fs, key=lambda S:bin(S).count('1')))
    for c in chains:
        i=orbit_of[c]
        # closure for every chain (letters not rotation-equivariant)
        for l in L:
            img=norm(set(z for z in (post(l,S) for S in c) if z))
            if img and img!=c: s.add_clause([-X(c),X(img)])  # images of chains under injections are chains
        if i in seen_rep: continue
        seen_rep.add(i)
        if len(c)>1:
            for j in range(len(c)): s.add_clause([-X(c),X(c[:j]+c[j+1:])])
        # one-step extensions
        exts=[]
        cs=set(c)
        for T in range(1,FULL+1):
            if T in cs: continue
            if all((T&S)==S or (T&S)==T for S in c):
                exts.append(X(norm(cs|{T})))
        s.add_clause([-X(c),Mv(i)]+sorted(set(exts)))
    # weighted at-most-k via per-size unary counters
    top=2*No
    groups={}
    for i,d in enumerate(sizes): groups.setdefault(d,[]).append(Mv(i))
    outs={}
    for d,ls in groups.items():
        cap=k//d+1; prev=None
        for idx_,x in enumerate(ls):
            cur=list(range(top+1, top+1+min(cap,idx_+1))); top+=len(cur)
            s.add_clause([-x,cur[0]])
            if prev is not None:
                for j in range(len(prev)):
                    if j<len(cur): s.add_clause([-prev[j],cur[j]])
                    if j+1<len(cur): s.add_clause([-prev[j],-x,cur[j+1]])
            prev=cur
        outs[d]=prev
    import itertools
    ds=sorted(outs)
    for combo in itertools.product(*[range(len(outs[d])+1) for d in ds]):
        tot=sum(d*c for d,c in zip(ds,combo))
        if tot>k and all(tot-d<=k for d,c in zip(ds,combo) if c>0):
            s.add_clause([-outs[d][c-1] for d,c in zip(ds,combo) if c>0])
    if verbose: print('encoded %.1fs'%(time.time()-t0),flush=True)
    r=s.solve(); s.delete()
    return r, time.time()-t0
if __name__=='__main__':
    which=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; ks=[int(a) for a in sys.argv[4].split(',')]
    L=G(n) if which=='G' else models(n)[which]
    cols=two(n) if cm=='2c' else idc(n)
    for k in ks:
        r,t=run(n,L,cols,k)
        print(which,n,cm,'k=%d'%k,'SAT' if r else 'UNSAT','%.1fs'%t,flush=True)
