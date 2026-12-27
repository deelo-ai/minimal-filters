# enumerate all valid families (as sets of maximal chains) with exactly k maximal chains, n points
import sys, pickle
from satphi import all_chains
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n=int(sys.argv[1]); k=int(sys.argv[2]); lim=int(sys.argv[3]); FULL=(1<<n)-1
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
    # exactness: m -> x and not ext
    cl.append([-top,v]);
    for e in exts: cl.append([-top,-e])
e=CardEnc.atmost(list(m.values()),bound=k,top_id=top,encoding=EncType.seqcounter)
fams=[]
with Solver(name='cadical153',bootstrap_with=cl+e.clauses) as s:
    while len(fams)<lim and s.solve():
        mod=set(l for l in s.get_model() if l>0)
        X=[c for c in ch if idx[frozenset(c)] in mod]
        fams.append([tuple(sorted(c,key=lambda S:(bin(S).count('1'),S))) for c in ch if m[idx[frozenset(c)]] in mod])
        s.add_clause([ (-idx[frozenset(c)] if idx[frozenset(c)] in mod else idx[frozenset(c)]) for c in ch])
pickle.dump(fams,open(f'opt{n}_{k}.pkl','wb'))
print(n,k,"families:",len(fams))
