# Exact solver using rotation symmetry: if the rotation r: i->i+1 is (the set-action of) a letter,
# then the down-closed family G is rotation-invariant and so is the set of its maximal elements.
# Variables per rotation orbit of candidate blocks; weighted cardinality via literal copies.
import sys,time
from mu import *
from fam import G,two,idc
from models import models
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
VERB=True
def rotS(S,n): return ((S<<1)|(S>>(n-1)))&((1<<n)-1)
def rotK(K,n): return frozenset(rotS(S,n) for S in K)
def run(n,L,cols,k,solver='cadical153'):
    V0=(1<<n)-1
    assert any(all(post(l,1<<i)==1<<((i+1)%n) for i in range(n)) for l in L), 'rotation letter needed'
    t=time.time(); R,bad,fams=build(n,L,V0,cols)
    fs=set(fams)
    rep={}; orbs=[]; forbidden=set()
    for K in fams:
        if K in rep: continue
        orb=[K]; J=rotK(K,n)
        while J!=K: orb.append(J); J=rotK(J,n)
        idx=len(orbs); orbs.append(orb)
        for J in orb: rep[J]=idx
        if not all(J in fs for J in orb): forbidden.add(idx)  # rot K not a candidate => K not in G
    No=len(orbs)
    X=lambda K: rep[K]+1
    Mv=lambda i: No+i+1
    cl=[[X(frozenset([V0]))]]+[[-(i+1)] for i in forbidden]
    for i,orb in enumerate(orbs):
        K=orb[0]
        if len(K)>1:
            for S in K: cl.append([-X(K),X(K-{S})] if (K-{S}) in rep else [-X(K)])
        for J in orb:   # letters are not rotation-equivariant: closure for every orbit member
            for l in L:
                img=frozenset(z for z in (post(l,S) for S in J) if z)
                if img and img!=J: cl.append([-X(J),X(img)] if img in rep else [-X(J)])
        ext_=sorted(set(X(K|{S}) for S in R if S not in K and (K|{S}) in rep))
        cl.append([-X(K),Mv(i)]+ext_)
    top=2*No
    sizes=[len(o) for o in orbs]
    Vorb=rep[frozenset([V0])]
    prime_like=all(d==n for i,d in enumerate(sizes) if i!=Vorb) and sizes[Vorb]==1
    if prime_like:
        # n*m + v <= k  with m = #non-V maximal orbits, v = [V-orbit maximal]
        b0=k//n; b1=(k-1)//n
        lits=[Mv(i) for i in range(No) if i!=Vorb]
        if b1<b0: lits=lits+[Mv(Vorb)]
        card=CardEnc.atmost(lits,bound=b0,top_id=top,encoding=EncType.seqcounter)
    else:
        # weighted constraint sum_i d_i*M_i <= k with d_i = orbit sizes (divisors of n):
        # unary (Sinz) counters per orbit size with explicit outputs, then forbid infeasible combos.
        groups={}
        for i,d in enumerate(sizes): groups.setdefault(d,[]).append(Mv(i))
        outs={}
        for d,ls in groups.items():
            cap=k//d+1   # we need to know whether count >= j for j<=cap
            # sequential counter: r[i][j] <=> at least j+1 of first i+1 literals true (j<cap)
            prev=None
            for idx_,x in enumerate(ls):
                cur=[]
                for j in range(min(cap,idx_+1)):
                    top+=1; cur.append(top)
                # r_i_0 >= x ; r_i_j >= r_{i-1}_j ; r_i_j >= r_{i-1}_{j-1} & x  (only upward implications needed)
                cl.append([-x,cur[0]])
                if prev is not None:
                    for j in range(len(prev)):
                        if j<len(cur): cl.append([-prev[j],cur[j]])
                        if j+1<len(cur): cl.append([-prev[j],-x,cur[j+1]])
                prev=cur
            outs[d]=prev  # outs[d][j] true if count >= j+1 (soundly forced upward)
        ds=sorted(outs)
        import itertools as _it
        ranges=[range(0,len(outs[d])+1) for d in ds]
        for combo in _it.product(*ranges):
            if sum(d*c for d,c in zip(ds,combo))>k and all((c==0 or True) for c in combo):
                # minimal infeasible combos suffice; add clause not(all counts >= combo)
                lits_=[-outs[d][c-1] for d,c in zip(ds,combo) if c>0]
                # only add if minimal: decreasing any positive coordinate makes it feasible
                minimal=all(sum(dd*cc for dd,cc in zip(ds,combo))-d<=k for d,c in zip(ds,combo) if c>0)
                if minimal and lits_: cl.append(lits_)
        card=type('C',(),{'clauses':[]})()
    if VERB: print('n',n,'cands',len(fams),'orbits',No,'built %.1fs'%(time.time()-t),flush=True)
    with Solver(name=solver,bootstrap_with=cl+card.clauses) as s:
        r=s.solve()
    return r,time.time()-t
if __name__=='__main__':
    which=sys.argv[1]; n=int(sys.argv[2]); cm=sys.argv[3]; ks=[int(a) for a in sys.argv[4].split(',')]
    L=G(n) if which=='G' else models(n)[which]
    cols=two(n) if cm=='2c' else idc(n)
    for k in ks:
        r,t=run(n,L,cols,k)
        print(which,n,cm,'k=%d'%k,'SAT' if r else 'UNSAT','%.1fs'%t,flush=True)
