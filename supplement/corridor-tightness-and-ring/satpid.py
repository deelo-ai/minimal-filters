# Exact SAT test: does PId_n (identity colours, V0=V) admit a closed family with <= k maximal chains?
# Options: 'lex' (lex-leader symmetry breaking for adjacent transpositions),
#          'cij' (implied cardinality constraints |C_{I,J}| >= f(n-|I|-|J|) for |I|+|J| <= depth, using known f values)
import sys, time, itertools
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from satphi import all_chains
F={0:1,1:1,2:2,3:4,4:8,5:16}
def build(n,k,opts,depth=1):
    FULL=(1<<n)-1
    ch=all_chains(n); key=[frozenset(c) for c in ch]
    idx={key[i]:i+1 for i in range(len(ch))}; top=len(ch); cl=[]; m={}
    for c in ch:
        v=idx[frozenset(c)]
        if len(c)==1: cl.append([v])
        else:
            for S in c: cl.append([-v, idx[frozenset(set(c)-{S})]])
        for y in range(n):
            R=frozenset(S&(FULL&~(1<<y)) for S in c)-{0}
            if R: cl.append([-v, idx[R]])
        cs=set(c); exts=[idx[frozenset(cs|{T})] for T in range(1,1<<n) if T not in cs and all((T&S)==T or (T&S)==S for S in c)]
        top+=1; m[v]=top; cl.append([-v]+exts+[top]); cl.append([-top,v])
        for e in exts: cl.append([-top,-e])
    def card_atmost(lits,b):
        nonlocal top
        e=CardEnc.atmost(lits,bound=b,top_id=top,encoding=EncType.seqcounter); top=max(top,e.nv); return e.clauses
    def card_atleast(lits,b):
        nonlocal top
        e=CardEnc.atleast(lits,bound=b,top_id=top,encoding=EncType.seqcounter); top=max(top,e.nv); return e.clauses
    cl+=card_atmost(list(m.values()),k)
    if 'cij' in opts:
        cnt=0
        for d in range(1,depth+1):
            if n-d not in F: continue
            for U in itertools.combinations(range(n),d):
                for Imask in range(1<<d):
                    I=sum(1<<U[i] for i in range(d) if Imask>>i&1); J=sum(1<<U[i] for i in range(d) if not Imask>>i&1)
                    lits=[m[idx[frozenset(c)]] for c in ch if any((S&I)==I and not (S&J) for S in c)]
                    cl+=card_atleast(lits,F[n-d]); cnt+=1
        print("implied constraints:",cnt)
    if 'lex' in opts:
        # lex-leader on the x variables for adjacent transpositions
        def perm_mask(S,p): return sum(1<<p[i] for i in range(n) if S>>i&1)
        for t in range(n-1):
            p=list(range(n)); p[t],p[t+1]=p[t+1],p[t]
            img=[idx[frozenset(perm_mask(S,p) for S in c)] for c in ch]
            pairs=[(i+1,img[i]) for i in range(len(ch)) if img[i]!=i+1]
            # x <=lex x∘p : encode with equality-prefix variables
            prev=None
            for (a,b) in pairs:
                # require: (prefix equal) -> a <= b  i.e. not(a and not b)
                if prev is None: cl.append([-a,b])
                else: cl.append([-prev,-a,b])
                top+=1; e=top  # e <-> prev & (a==b)
                if prev is None:
                    cl+= [[-e,-a,b],[-e,a,-b],[e,a,b],[e,-a,-b]]
                else:
                    cl+= [[-e,prev],[-e,-a,b],[-e,a,-b],[e,-prev,a,b],[e,-prev,-a,-b]]
                prev=e
    return cl
if __name__=='__main__':
    n=int(sys.argv[1]); k=int(sys.argv[2]); opts=sys.argv[3].split(',') if len(sys.argv)>3 else []
    depth=int(sys.argv[4]) if len(sys.argv)>4 else 1
    t=time.time(); cl=build(n,k,opts,depth)
    print("clauses",len(cl),"build",round(time.time()-t,1),"s",flush=True)
    with Solver(name='cadical153',bootstrap_with=cl) as s:
        r=s.solve()
    print(f"n={n} k={k} opts={opts} depth={depth}: {'SAT' if r else 'UNSAT'} total {time.time()-t:.1f}s")
