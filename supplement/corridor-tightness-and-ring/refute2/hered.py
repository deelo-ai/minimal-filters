# independent: min #maximal chains of a down-closed, restriction-closed chain family G containing {S} for all S in hereditary Ss
import itertools,sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=4; full=15
facets=[0b0111,0b1011,0b1101]  # {0,1,2},{0,1,3},{0,2,3}
Ss=sorted(set(S for F in facets for S in range(1,16) if S&F==S))
print(len(Ss),"sets")
ch=[]
def ext(c):
    ch.append(tuple(c))
    for S in Ss:
        if S!=c[-1] and S&c[-1]==c[-1]: ext(c+[S])
for S in Ss: ext([S])
idx={c:i+1 for i,c in enumerate(ch)}; top=len(ch); cl=[]; mv=[]
def rs(c,D):
    out=[]
    for S in c:
        T=S&D
        if T and (not out or out[-1]!=T): out.append(T)
    return tuple(out)
for c in ch:
    v=idx[c]
    if len(c)==1: cl.append([v])
    for i in range(len(c)):
        if len(c)>1: cl.append([-v,idx[c[:i]+c[i+1:]]])
    for e in range(n):
        R=rs(c,full&~(1<<e))
        if R: cl.append([-v,idx[R]])
    E=[]
    for T in Ss:
        if T in c: continue
        if all((T&S)==T or (T&S)==S for S in c):
            E.append(idx[tuple(sorted(c+(T,),key=lambda Z:(bin(Z).count('1'),Z)))])
    top+=1; mv.append(top); cl.append([-v]+E+[top])
for k in range(4,8):
    e=CardEnc.atmost(mv,bound=k,top_id=top,encoding=EncType.seqcounter)
    s=Cadical153(bootstrap_with=cl+e.clauses); r=s.solve()
    print(k,r)
    if r:
        mod=set(l for l in s.get_model() if l>0); G=[c for c in ch if idx[c] in mod]
        M=[c for c in G if not any(set(c)<set(d) for d in G)]
        st=lambda S:''.join(str(i) for i in range(n) if S>>i&1)
        print([[st(S) for S in c] for c in M]); break
