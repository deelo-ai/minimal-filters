# SAT search for a mode={mode} counterexample(n): a valid PId_n family M (|M|=s) with
# |max A_y| + |max B_y| >= s+1 for EVERY y.  Independent encoding.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); s=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'Y'
full=(1<<n)-1
sets=list(range(1,full+1))
def chains_on(U):
    res=[]
    subs=[S for S in sets if S&~U==0]
    def ext(ch):
        res.append(tuple(ch))
        for S in subs:
            if (ch[-1]&S)==ch[-1] and S!=ch[-1]: ext(ch+[S])
    for S in subs: ext([S])
    return res
chains=chains_on(full)
cnt=[0]
def new():
    cnt[0]+=1; return cnt[0]
x={K:new() for K in chains}
cl=[]
def restrict(K,D):
    out=[]
    for S in K:
        T=S&D
        if T and (not out or out[-1]!=T): out.append(T)
    return tuple(out)
for K in chains:
    if len(K)==1: cl.append([x[K]])
    else:
        for i in range(len(K)): cl.append([-x[K], x[K[:i]+K[i+1:]]])
    for e in range(n):
        R=restrict(K, full&~(1<<e))
        if R: cl.append([-x[K], x[R]])
def exts(K):
    out=[]
    for S in sets:
        if S in K: continue
        if all((S&T)==S or (S&T)==T for T in K):
            out.append(tuple(sorted(K+(S,),key=lambda Z:(bin(Z).count('1'),Z))))
    return out
m={}
for K in chains:
    mv=new(); m[K]=mv
    E=[x[K2] for K2 in exts(K)]
    cl.append([-x[K]]+E+[mv]); cl.append([-mv,x[K]])
    for e in E: cl.append([-mv,-e])
def card_eq(lits,k):
    global cl
    e1=CardEnc.atmost(lits=lits,bound=k,top_id=cnt[0],encoding=EncType.seqcounter); cnt[0]=max(cnt[0],e1.nv); cl+=e1.clauses
    e2=CardEnc.atleast(lits=lits,bound=k,top_id=cnt[0],encoding=EncType.seqcounter); cnt[0]=max(cnt[0],e2.nv); cl+=e2.clauses
def card_ge(lits,k):
    global cl
    e2=CardEnc.atleast(lits=lits,bound=k,top_id=cnt[0],encoding=EncType.seqcounter); cnt[0]=max(cnt[0],e2.nv); cl+=e2.clauses
card_eq(list(m.values()), s)
allmax=[]
for y in range(n):
    yb=1<<y; U=full&~yb
    Lc=chains_on(U); Ls=set(Lc)
    srcA={L:[] for L in Lc}; srcB={L:[] for L in Lc}
    for K in chains:
        if not K[0]&yb:
            L=tuple(S for S in K if not S&yb); srcA[L].append(m[K])
        if K[-1]&yb:
            L=restrict(K,U); 
            if L: srcB[L].append(m[K])
    def maxlits(src):
        a={}
        for L in Lc:
            v=new(); a[L]=v
            cl.append([-v]+src[L])
            for t in src[L]: cl.append([v,-t])
        mx=[]
        for L in Lc:
            v=new(); mx.append(v)
            sup=[a[L2] for L2 in Lc if len(L2)>len(L) and set(L)<=set(L2)]
            cl.append([-v,a[L]]); 
            for t in sup: cl.append([-v,-t])
            cl.append([v,-a[L]]+sup)
        return mx
    mA=maxlits(srcA); mB=maxlits(srcB)
    if mode=='Y': card_ge(mA+mB, s+1)
    allmax+=mA+mB
if mode=='X': card_ge(allmax,(n+1)*s+1)
sol=Cadical153(bootstrap_with=cl)
r=sol.solve()
print(f"n={n} s={s}: mode={mode} counterexample {'FOUND (SAT)' if r else 'none (UNSAT)'}",flush=True)
if r:
    mod=set(l for l in sol.get_model() if l>0)
    M=[K for K in chains if m[K] in mod]
    st=lambda S:''.join(str(i) for i in range(n) if S>>i&1)
    print([[st(S) for S in K] for K in M])
