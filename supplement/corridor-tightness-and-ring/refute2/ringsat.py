# Independent SAT: min #maximal elements of a down-closed family of chains (of nonempty subsets of Z_n)
# containing every {S}, closed under letters a (rotation) and b (0->dead,1->0,i->i), i.e. min(G_n) via Lemma 1'.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); k=int(sys.argv[2])
full=(1<<n)-1
def a(S): return frozenset((i+1)%n for i in S)
def b(S): return frozenset((0 if i==1 else i) for i in S if i!=0)
sets=[frozenset(i for i in range(n) if m>>i&1) for m in range(1,full+1)]
# enumerate chains
chains=[]
def ext(ch):
    chains.append(frozenset(ch))
    top=ch[-1]
    for S in sets:
        if top<S: ext(ch+[S])
for S in sets: ext([S])
idx={K:i+1 for i,K in enumerate(chains)}
cl=[]
for K in chains:
    v=idx[K]
    if len(K)==1: cl.append([v])
    # down-closed: remove one element
    if len(K)>1:
        for S in K: cl.append([-v, idx[K-{S}]])
    for f in (a,b):
        K2=frozenset(T for T in (f(S) for S in K) if T)
        if K2: cl.append([-v, idx[K2]])  # images of a chain under a partial injection are chains
# maximal indicators
top=len(chains); mvar={}
for K in chains:
    top+=1; m=top; mvar[K]=m
    L=sorted(K,key=len)
    exts=[]
    for S in sets:
        if S in K: continue
        if all(S<T or T<S for T in K): exts.append(idx[K|{S}])
    cl.append([-idx[K]]+[m]+exts)  # x_K and no extension -> m
enc=CardEnc.atmost(lits=list(mvar.values()),bound=k,top_id=top,encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+enc.clauses)
r=s.solve()
print(f"n={n} chains={len(chains)} k={k} {'SAT' if r else 'UNSAT'}")
if r:
    mod=set(l for l in s.get_model() if l>0)
    G=[K for K in chains if idx[K] in mod]
    M=[K for K in G if not any(K<K2 for K2 in G)]
    print("maximal:",len(M))
