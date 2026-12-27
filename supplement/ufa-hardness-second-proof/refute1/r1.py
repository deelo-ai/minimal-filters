# Refuter-1 own code: F_N from sso-upper text, run-counting unambiguity, direct min separating DFA by SAT.
import sys, itertools
from collections import defaultdict
from pysat.solvers import Cadical153

def trie_nfas(fams, m):
    # union of trie DFAs (one per family); states (idx, prefix); returns init set, delta dict, final set, level
    init=set(); d=defaultdict(set); fin=set()
    for idx,fam in enumerate(fams):
        pre={p[:t] for p in fam for t in range(m+1)}
        init.add((idx,''))
        for q in pre:
            for c in '01*':
                if q+c in pre: d[((idx,q),c)].add((idx,q+c))
        for p in fam: fin.add((idx,p))
    return init,d,fin

def build_FN(fams, m, n1):
    init,d,fin=trie_nfas(fams,m)
    E=defaultdict(set); V0={('clk',0)}|{('z',q) for q in init}
    def add(u,y,w): E[(u,y)].add(w)
    states=set(init)|{w for s in d.values() for w in s}
    lev=lambda q: len(q[1])
    for t in range(m):
        for c in '01*': add(('clk',t),c,('clk',t+1))
    add(('clk',m),'#',('lam',0))
    for t in range(m+1): add(('clk',t),'K','o1')
    for q in states:
        for c in '01*':
            for q2 in d.get((q,c),()):
                add(('z',q),c,('z',q2))
                if c in '01': add(('z',q),c,('tok',q2,lev(q2),c))
                for i in range(1,m+1):
                    for a in '01':
                        if i<=lev(q): add(('tok',q,i,a),c,('tok',q2,i,a))
        if q in fin:
            for i in range(1,m+1):
                for a in '01': add(('tok',q,i,a),'#',('ell',0,i,a))
    for e in range(n1+1):
        for i in range(1,m+1):
            for b in '01':
                if e<n1:
                    for c in '01': add(('ell',e,i,b),c,('ell',e+1,i,b))
                add(('ell',e,i,b),'q%d'%i,'o'+b)
        if e<n1:
            for c in '01':
                add(('lam',e),c,('lam',e+1)); add(('lam',e),c,('reg',e+1,e+1,c))
        add(('lam',e),'K','o0')
        for e2 in range(n1+1): add(('lam',e),'k%d'%e2,'o1' if e2==e else 'o0')
        for j in range(1,n1+1):
            for c in '01':
                if e<n1 and j<=e: 
                    for c2 in '01': add(('reg',e,j,c),c2,('reg',e+1,j,c))
                if j<=e: add(('reg',e,j,c),'r%d'%j,'o'+c)
    alph=sorted({y for (_,y) in E})
    return V0,E,alph

def explore(V0,E,alph,fins):
    # configurations: dict vertex->number of runs; returns max runs into each final set, the words of each language
    start=tuple(sorted((v,1) for v in V0))
    maxruns={k:0 for k in fins}; langs={k:[] for k in fins}; locinj_viol=0
    stack=[(start,'')]; words=[]
    while stack:
        conf,w=stack.pop()
        cd=dict(conf)
        for k,F in fins.items():
            r=sum(cd.get(v,0) for v in F)
            if r>0: langs[k].append(w)
            maxruns[k]=max(maxruns[k],r)
        words.append((w,frozenset(cd)))
        for y in alph:
            nc=defaultdict(int); src=defaultdict(int)
            for v,n in conf:
                for u in E.get((v,y),()):
                    nc[u]+=n; src[u]+=1
            if any(s>1 for s in src.values()): locinj_viol+=1
            if nc: stack.append((tuple(sorted(nc.items(),key=repr)),w+(y if len(y)==1 else '<'+y+'>')))
    return maxruns,langs,locinj_viol,words

def tokenize(w):
    out=[];i=0
    while i<len(w):
        if w[i]=='<': j=w.index('>',i); out.append(w[i+1:j]); i=j+1
        else: out.append(w[i]); i+=1
    return tuple(out)

def min_sep(L1,L0,lo,hi):
    # complete DFA identification over APTA of L1 u L0, my own encoding
    L1=[tokenize(w) for w in L1]; L0=[tokenize(w) for w in L0]
    nodes={():0}; par={}; 
    for w in L1+L0:
        for t in range(1,len(w)+1):
            if w[:t] not in nodes: nodes[w[:t]]=len(nodes); par[w[:t]]=(w[:t-1],w[t-1])
    lab={}
    for w in L1: lab[w]=1
    for w in L0: assert w not in lab; lab[w]=0
    syms=sorted({w[-1] for w in nodes if w})
    for k in range(lo,hi+1):
        cnt=[0]
        def nv(): cnt[0]+=1; return cnt[0]
        x={(n,q):nv() for n in nodes for q in range(k)}
        acc={q:nv() for q in range(k)}
        tr={(q,a,r):nv() for q in range(k) for a in syms for r in range(k)}
        s=Cadical153(); 
        s.add_clause([x[((),0)]])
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
                for r in range(k):
                    s.add_clause([-x[(p,q)],-tr[(q,a,r)],x[(n,r)]])
        for w,l in lab.items():
            for q in range(k): s.add_clause([-x[(w,q)], acc[q] if l else -acc[q]])
        # symmetry: none beyond root (sound)
        r=s.solve(); s.delete()
        if r: return k
    return None

def hitnum(fam,m):
    pts=[''.join(p) for p in itertools.product('01',repeat=m)]
    hits=lambda s,p: all(c=='*' or c==s[i] for i,c in enumerate(p))
    for h in range(1,len(pts)+1):
        for H in itertools.combinations(pts,h):
            if all(any(hits(s,p) for s in H) for p in fam): return h

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='m1':
        m=1; n1=int(sys.argv[2]); T=2**(n1+1)-1; Pmax=(3**(m+1)-1)//2
        allp=['0','1','*']
        for r in range(1,4):
            for fam in itertools.combinations(allp,r):
                V0,E,alph=build_FN([list(fam)],m,n1)
                fins={'1':{'o1'},'0':{'o0'}}
                mr,langs,li,_=explore(V0,E,alph,fins)
                h=hitnum(fam,m)
                ms=min_sep(langs['1'],langs['0'],1,h*T+Pmax+2)
                print(fam,'h',h,'T',T,'locinj_viol',li,'maxruns',mr,'|L1|',len(langs['1']),'|L0|',len(langs['0']),'min_sep',ms,'hT+1',h*T+1,'hT+Pmax+2',h*T+Pmax+2,flush=True)
    if mode=='amb':
        import random; random.seed(int(sys.argv[2])); m=int(sys.argv[3]); n1=1
        allp=[''.join(p) for p in itertools.product('01*',repeat=m)]
        for it in range(int(sys.argv[4])):
            fam=random.sample(allp,random.randint(1,4))
            V0,E,alph=build_FN([fam],m,n1)
            mr,langs,li,_=explore(V0,E,alph,{'1':{'o1'},'0':{'o0'}})
            f2=random.sample(allp,random.randint(1,3))
            V0b,Eb,alphb=build_FN([fam,f2],m,n1)
            mrb,_,lib,_=explore(V0b,Eb,alphb,{'1':{'o1'},'0':{'o0'}})
            print(fam,'DFA: locinj_viol',li,'maxruns',mr,'| union with',f2,'maxruns',mrb,flush=True)
