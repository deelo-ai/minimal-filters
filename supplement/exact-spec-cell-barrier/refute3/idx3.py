# Independent re-check of the index family X_n: own NFA, own cells/Bad/kappa, own APTA-SAT min DFA.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def build(n):
    tr = {}  # (state, letter) -> set
    def add(s,a,t): tr.setdefault((s,a),set()).add(t)
    I = set()
    for k in range(n):
        I.add(('p',k,0) if k>0 else ('pre',k))
    # bits
    for k in range(n):
        for j in range(k):
            for x in (0,1):
                if j+1 < k: add(('p',k,j),x,('p',k,j+1))
                else: add(('p',k,j),x,('v',k,x,k+1))
        if k==0:
            for x in (0,1): add(('pre',0),x,('v',0,x,1))
        for j in range(k+1,n):
            for b in (0,1):
                for x in (0,1): add(('v',k,b,j),x,('v',k,b,j+1))
    I = {('p',k,0) for k in range(1,n)} | {('pre',0)}
    for k in range(n):
        for b in (0,1):
            add(('v',k,b,n),'#','ACC'); add(('v',k,b,n),('y',k),('w',k,b)); add(('w',k,b),'#','REJ')
    for k1 in range(n):
        for k2 in range(n):
            if k1==k2: continue
            for b1 in (0,1):
                b2=1-b1; s=('s',k1,b1,k2,b2)
                add(('w',k1,b1),s,'ACC'); add(('w',k2,b2),s,'REJ')
    return I,tr
def words(I,tr,F):
    res=[]; stack=[(frozenset(I),())]
    while stack:
        S,w=stack.pop()
        if F in S: res.append(w)
        letters={a for (s,a) in tr if s in S}
        for a in letters:
            T=frozenset(t for s in S for t in tr.get((s,a),()))
            if T: stack.append((T,w+(a,)))
    return res
def cells(I,tr):
    seen={frozenset(I)}; st=[frozenset(I)]
    while st:
        S=st.pop()
        for a in {a for (s,a) in tr if s in S}:
            T=frozenset(t for s in S for t in tr.get((s,a),()))
            if T and T not in seen: seen.add(T); st.append(T)
    return seen
def bad(tr,states):
    B={('ACC','REJ'),('REJ','ACC')}; ch=True
    pre={}
    for (s,a),ts in tr.items():
        for t in ts: pre.setdefault((t,a),set()).add(s)
    letters={a for (_,a) in tr}
    while ch:
        ch=False
        for (u,v) in list(B):
            for a in letters:
                for u2 in pre.get((u,a),()):
                    for v2 in pre.get((v,a),()):
                        if (u2,v2) not in B: B.add((u2,v2)); B.add((v2,u2)); ch=True
    return B
def chi(cl,B):
    cl=list(cl)
    E=[(i,j) for i in range(len(cl)) for j in range(i+1,len(cl)) if any((u,v) in B for u in cl[i] for v in cl[j])]
    for k in range(1,10):
        s=Cadical153(); var=lambda i,c: i*k+c+1
        for i in range(len(cl)): s.add_clause([var(i,c) for c in range(k)])
        for i,j in E:
            for c in range(k): s.add_clause([-var(i,c),-var(j,c)])
        if s.solve(): return k
def minsep(P,N,maxk=20):
    nodes={():0}; lab={}
    for w,l in [(w,1) for w in P]+[(w,0) for w in N]:
        for t in range(1,len(w)+1):
            if w[:t] not in nodes: nodes[w[:t]]=len(nodes)
        lab[nodes[w]]=l
    par=[(nodes[w[:-1]],w[-1],nodes[w]) for w in nodes if w]
    alph=sorted({a for _,a,_ in par},key=str)
    for k in range(1,maxk):
        s=Cadical153(); cnt=[0]
        def nv(): cnt[0]+=1; return cnt[0]
        x={(v,q):nv() for v in range(len(nodes)) for q in range(k)}
        acc={q:nv() for q in range(k)}
        d={(q,a,r):nv() for q in range(k) for a in alph for r in range(k)}
        for v in range(len(nodes)):
            s.add_clause([x[v,q] for q in range(k)])
        s.add_clause([x[0,0]])
        for q in range(k):
            for a in alph:
                for r in range(k):
                    for r2 in range(r+1,k): s.add_clause([-d[q,a,r],-d[q,a,r2]])
        for (p,a,c) in par:
            for q in range(k):
                for r in range(k):
                    s.add_clause([-x[p,q],-x[c,r],d[q,a,r]])
                    s.add_clause([-x[p,q],-d[q,a,r],x[c,r]])
        for v,l in lab.items():
            for q in range(k): s.add_clause([-x[v,q], acc[q] if l else -acc[q]])
        if s.solve(): return k
for n in range(2,int(sys.argv[1])+1):
    I,tr=build(n); P=words(I,tr,'ACC'); N=words(I,tr,'REJ')
    assert not set(P)&set(N)
    C=cells(I,tr); B=bad(tr,None)
    states={s for (s,a) in tr}|{t for ts in tr.values() for t in ts}
    print(n,'|V|',len(states),'cells',len(C),'kappa',chi(C,B),'minsep',minsep(P,N),flush=True)
