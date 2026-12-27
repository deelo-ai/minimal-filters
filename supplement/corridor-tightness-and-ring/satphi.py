# SAT: is there a valid family (Lemma 1' for PId_n, identity colours) with objective <= k ?
# objective 'cnt' = number of maximal chains; 'phi' = sum min(|K|,2) over maximal chains
import sys, time, itertools
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
def all_chains(n):
    P=range(1,1<<n); out=[]
    def ext(c):
        out.append(tuple(c))
        for S in P:
            if S!=c[-1] and S&c[-1]==c[-1]: ext(c+[S])
    for S in P: ext([S])
    return out
def build(n,obj,k):
    FULL=(1<<n)-1
    ch=all_chains(n); idx={frozenset(c):i+1 for i,c in enumerate(ch)}
    N=len(ch); top=N
    cl=[]
    m={}; mp={}
    for c in ch:
        v=idx[frozenset(c)]
        if len(c)==1: cl.append([v])
        else:
            for S in c: cl.append([-v, idx[frozenset(set(c)-{S})]])
        for y in range(n):
            R=frozenset(S&(FULL&~(1<<y)) for S in c)-{0}
            if R: cl.append([-v, idx[R]])
        # extensions
        cs=set(c); exts=[]
        for T in range(1,1<<n):
            if T in cs: continue
            if all((T&S)==T or (T&S)==S for S in c): exts.append(idx[frozenset(cs|{T})])
        top+=1; m[v]=top
        cl.append([-v]+exts+[top])
        if obj=='phi' and len(c)>=2:
            top+=1; mp[v]=top; cl.append([-m[v],top])
    lits=list(m.values())+list(mp.values())
    card=CardEnc.atmost(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
    return ch,idx,m,cl+card.clauses
if __name__=='__main__':
    n=int(sys.argv[1]); obj=sys.argv[2]; k=int(sys.argv[3])
    t=time.time()
    ch,idx,m,cl=build(n,obj,k)
    with Solver(name='cadical153',bootstrap_with=cl) as s:
        r=s.solve()
        print(f"n={n} obj={obj} k={k} chains={len(ch)} -> {'SAT' if r else 'UNSAT'} ({time.time()-t:.1f}s)")
        if r:
            mod=set(l for l in s.get_model() if l>0)
            mx=[c for c in ch if m[idx[frozenset(c)]] in mod and idx[frozenset(c)] in mod]
            print(" maximal chains:",len(mx))
