# PId_n (sensing-only / unions of DFAs) exact decision with a symmetry-breaking clause:
# the problem is S_n-invariant, and some maximal chain contains V; after renaming vertices that chain
# consists of initial segments [0,p).  Chains are tuples of bitmasks; G down-closed, deletion-closed.
import sys, time, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); k=int(sys.argv[2]); sb=(sys.argv[3]=='sb') if len(sys.argv)>3 else True
t0=time.time(); FULL=(1<<n)-1
chains=[]
sup={S:[T for T in range(1,FULL+1) if T!=S and (T&S)==S] for S in range(1,FULL+1)}
def ext(c):
    chains.append(c)
    for T in sup[c[-1]]: ext(c+(T,))
for S in range(1,FULL+1): ext((S,))
idx={c:i+1 for i,c in enumerate(chains)}; N=len(chains)
M=lambda c: N+idx[c]
s=Solver(name='cadical153')
s.add_clause([idx[(FULL,)]])
norm=lambda fs: tuple(sorted(fs,key=lambda S:bin(S).count('1')))
for c in chains:
    if len(c)>1:
        for j in range(len(c)): s.add_clause([-idx[c],idx[c[:j]+c[j+1:]]])
    for y in range(n):
        D=FULL&~(1<<y)
        img=norm(set(S&D for S in c)-{0})
        if img and img!=c: s.add_clause([-idx[c],idx[img]])
    cs=set(c); exts=[]
    for T in range(1,FULL+1):
        if T not in cs and all((T&S)==S or (T&S)==T for S in c): exts.append(idx[norm(cs|{T})])
    s.add_clause([-idx[c],M(c)]+exts)
if sb:
    init=[(1<<p)-1 for p in range(1,n+1)]
    cands=[]
    for r in range(0,n):
        for sub in itertools.combinations(init[:-1],r):
            cands.append(tuple(sorted(sub))+(FULL,))
    s.add_clause([M(c) for c in cands])
card=CardEnc.atmost([M(c) for c in chains],bound=k,top_id=2*N,encoding=EncType.seqcounter)
for cl in card.clauses: s.add_clause(cl)
print('n',n,'chains',N,'encoded %.1fs'%(time.time()-t0),flush=True)
r=s.solve()
print('PId',n,'k=%d'%k,'symbreak' if sb else 'plain','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t0),flush=True)
