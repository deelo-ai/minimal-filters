# for each count c (exactly <=c maximal chains), find min number s' of ... we compute min d (long chains) and min s (singletons) subject to count<=c
import sys
from satphi import all_chains
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n=int(sys.argv[1]); FULL=(1<<n)-1
ch=all_chains(n); idx={frozenset(c):i+1 for i,c in enumerate(ch)}; top=len(ch); cl=[]; m={}
for c in ch:
    v=idx[frozenset(c)]
    if len(c)==1: cl.append([v])
    else:
        for S in c: cl.append([-v, idx[frozenset(set(c)-{S})]])
    for y in range(n):
        R=frozenset(S&(FULL&~(1<<y)) for S in c)-{0}
        if R: cl.append([-v, idx[R]])
    cs=set(c); exts=[idx[frozenset(cs|{T})] for T in range(1,1<<n) if T not in cs and all((T&S)==T or (T&S)==S for S in c)]
    top+=1; m[v]=top; cl.append([-v]+exts+[top])
longs=[m[idx[frozenset(c)]] for c in ch if len(c)>=2]; sing=[m[idx[frozenset(c)]] for c in ch if len(c)==1]
allm=list(m.values())
def sat(cmax, dmax=None, smax=None):
    global top
    extra=[]; t=top
    e=CardEnc.atmost(allm,bound=cmax,top_id=t,encoding=EncType.seqcounter); extra+=e.clauses; t=max(t,e.nv)
    if dmax is not None:
        e=CardEnc.atmost(longs,bound=dmax,top_id=t,encoding=EncType.seqcounter); extra+=e.clauses; t=max(t,e.nv)
    if smax is not None:
        e=CardEnc.atmost(sing,bound=smax,top_id=t,encoding=EncType.seqcounter); extra+=e.clauses; t=max(t,e.nv)
    with Solver(name='cadical153',bootstrap_with=cl+extra) as s: return s.solve()
for c in range(2**(n-1), 2**n):
    if not sat(c): print("c",c,"UNSAT"); continue
    d=0
    while not sat(c,dmax=d): d+=1
    s=0
    while not sat(c,smax=s): s+=1
    print("count<=",c," min #long =",d," min #singletons =",s)
