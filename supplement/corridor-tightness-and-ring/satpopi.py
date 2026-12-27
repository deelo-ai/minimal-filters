# POPI_n (ring: a=rotation, b=slide 1->0, crash at 0), identity colours, V0=V. Chains as variables.
# mode 'free': plain minimum; mode 'forced': additionally force all 2-chains {x}<{x,y}.
import sys,time
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from satphi import all_chains
from popi import rot, slide
def build(n,k,mode):
    ch=all_chains(n); idx={frozenset(c):i+1 for i,c in enumerate(ch)}; top=len(ch); cl=[]; m={}
    for c in ch:
        v=idx[frozenset(c)]
        if len(c)==1: cl.append([v])
        else:
            for S in c: cl.append([-v, idx[frozenset(set(c)-{S})]])
        for f in (lambda S:rot(n,S), lambda S:slide(n,S)):
            R=frozenset(x for x in (f(S) for S in c) if x)
            if R: cl.append([-v, idx[R]])
        cs=set(c); exts=[idx[frozenset(cs|{T})] for T in range(1,1<<n) if T not in cs and all((T&S)==T or (T&S)==S for S in c)]
        top+=1; m[v]=top; cl.append([-v]+exts+[top]); cl.append([-top,v])
        for e in exts: cl.append([-top,-e])
    if mode=='forced':
        for x in range(n):
            for y in range(n):
                if x!=y: cl.append([idx[frozenset([1<<x,(1<<x)|(1<<y)])]])
    e=CardEnc.atmost(list(m.values()),bound=k,top_id=top,encoding=EncType.seqcounter)
    return ch,idx,m,cl+e.clauses
if __name__=='__main__':
    n=int(sys.argv[1]); k=int(sys.argv[2]); mode=sys.argv[3]
    t=time.time(); ch,idx,m,cl=build(n,k,mode)
    with Solver(name='cadical153',bootstrap_with=cl) as s:
        r=s.solve()
        print(f"POPI n={n} k={k} {mode}: {'SAT' if r else 'UNSAT'} {time.time()-t:.1f}s")
        if r and len(sys.argv)>4:
            mod=set(l for l in s.get_model() if l>0)
            st=lambda S:''.join(str(i) for i in range(n) if S>>i&1)
            for c in ch:
                if m[idx[frozenset(c)]] in mod: print('  ',[st(S) for S in c])
