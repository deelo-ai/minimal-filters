import sys, itertools
from collections import defaultdict
from pysat.solvers import Cadical153
import r1
def sep_sat(L1,L0,ks):
    L1=[r1.tokenize(w) for w in L1]; L0=[r1.tokenize(w) for w in L0]
    lab={w:1 for w in L1}; lab.update({w:0 for w in L0})
    nodes={():0}; par={}
    for w in lab:
        for t in range(1,len(w)+1):
            if w[:t] not in nodes: nodes[w[:t]]=len(nodes); par[w[:t]]=(w[:t-1],w[t-1])
    suf=defaultdict(dict)  # node -> {suffix: label}
    for w,l in lab.items():
        for t in range(len(w)+1): suf[w[:t]][w[t:]]=l
    def incons(u,v):
        su,sv=suf[u],suf[v]
        if len(su)>len(sv): su,sv=sv,su
        return any(s in sv and sv[s]!=l for s,l in su.items())
    nl=sorted(nodes,key=len); cl=[]
    for u in nl:
        if all(incons(u,v) for v in cl): cl.append(u)
    syms=sorted({w[-1] for w in nodes if w}); out={}
    for k in ks:
        if len(cl)>k: out[k]=False; continue
        cnt=[0]
        def nv(): cnt[0]+=1; return cnt[0]
        x={(n,q):nv() for n in nodes for q in range(k)}; acc={q:nv() for q in range(k)}
        tr={(q,a,r):nv() for q in range(k) for a in syms for r in range(k)}
        s=Cadical153()
        for i,u in enumerate(cl): s.add_clause([x[(u,i)]])
        for n in nodes:
            s.add_clause([x[(n,q)] for q in range(k)])
            for q in range(k):
                for r in range(q+1,k): s.add_clause([-x[(n,q)],-x[(n,r)]])
        for q in range(k):
            for a in syms:
                s.add_clause([tr[(q,a,r)] for r in range(k)])
                for r in range(k):
                    for r2 in range(r+1,k): s.add_clause([-tr[(q,a,r)],-tr[(q,a,r2)]])
        for n,(p,a) in par.items():
            for q in range(k):
                for r in range(k): s.add_clause([-x[(p,q)],-tr[(q,a,r)],x[(n,r)]])
        for w,l in lab.items():
            for q in range(k): s.add_clause([-x[(w,q)], acc[q] if l else -acc[q]])
        out[k]=s.solve(); s.delete()
    return len(cl),out
m=1; n1=2; T=7
for fam in [['0','1'],['*','0','1'],['0'],['*']]:
    V0,E,alph=r1.build_FN([fam],m,n1)
    mr,langs,li,_=r1.explore(V0,E,alph,{'1':{'o1'},'0':{'o0'}})
    h=r1.hitnum(fam,m)
    cl,out=sep_sat(langs['1'],langs['0'],range(h*T,h*T+5))
    print(fam,'h',h,'clique',cl,{k:v for k,v in out.items()},flush=True)
