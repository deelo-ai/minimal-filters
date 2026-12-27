"""Refuter-1 own code: search for counterexamples to Conjecture M (free disjunctive power, k=2).
Independent APTA/SAT encoding (python-sat), own product generator.
usage: msearch.py SEED N L SIGMA TIMEOUT"""
import sys, random, itertools, time
from pysat.solvers import Cadical153
from scipy.optimize import linprog
import numpy as np

def apta(sample):
    idx={():0}; par=[None]; let=[None]; lab={}
    for w,b in sample.items():
        for i in range(1,len(w)+1):
            p=w[:i]
            if p not in idx: idx[p]=len(par); par.append(idx[w[:i-1]]); let.append(w[i-1])
        lab[idx[w]]=b
    return idx,par,let,lab

def dist(sample):
    idx,par,let,lab=apta(sample)
    ch=[{} for _ in par]
    for v in range(1,len(par)): ch[par[v]][let[v]]=v
    memo={}
    def d(u,v):
        if u==v: return False
        key=(min(u,v),max(u,v))
        if key in memo: return memo[key]
        r= (u in lab and v in lab and lab[u]!=lab[v])
        if not r:
            for a,cu in ch[u].items():
                cv=ch[v].get(a)
                if cv is not None and d(cu,cv): r=True;break
        memo[key]=r; return r
    return idx,par,let,lab,ch,d

def solve(sample,k,clique,timeout=None):
    idx,par,let,lab=apta(sample)
    n=len(par); alph=sorted(set(a for a in let[1:]))
    c=0
    def nv():
        nonlocal c; c+=1; return c
    x=[[nv() for q in range(k)] for v in range(n)]
    t={(q,a,r):nv() for q in range(k) for a in alph for r in range(k)}
    f=[nv() for q in range(k)]
    S=Cadical153()
    for v in range(n):
        S.add_clause(x[v])
        for q in range(k):
            for r in range(q+1,k): S.add_clause([-x[v][q],-x[v][r]])
    for q in range(k):
        for a in alph:
            S.add_clause([t[q,a,r] for r in range(k)])
            for r in range(k):
                for s in range(r+1,k): S.add_clause([-t[q,a,r],-t[q,a,s]])
    for v in range(1,n):
        p=par[v]; a=let[v]
        for q in range(k):
            for r in range(k):
                S.add_clause([-x[p][q],-t[q,a,r],x[v][r]])
    for v,b in lab.items():
        for q in range(k): S.add_clause([-x[v][q], f[q] if b else -f[q]])
    if len(clique)>k: return False
    for i,v in enumerate(clique): S.add_clause([x[v][i]])
    if timeout:
        import threading
        tm=threading.Timer(timeout, S.interrupt); tm.start()
        r=S.solve_limited(expect_interrupt=True); tm.cancel()
    else: r=S.solve()
    S.delete(); return r

def clique_of(sample):
    idx,par,let,lab,ch,d=dist(sample)
    order=sorted(range(len(par)),key=lambda v:len([1 for _ in iter(int,1)]) if False else 0)
    best=[]
    nodes=list(range(len(par)))
    # depth
    dep=[0]*len(par)
    for v in range(1,len(par)): dep[v]=dep[par[v]]+1
    nodes.sort(key=lambda v:dep[v]); nodes=nodes[:300]
    for s in nodes[:30]:
        cl=[s]
        for v in nodes:
            if v not in cl and all(d(v,u) for u in cl): cl.append(v)
        if len(cl)>len(best): best=cl
    return best

def minsep(sample,lo=1,hi=20,timeout=None):
    cl=clique_of(sample); k=max(lo,len(cl),1)
    while k<=hi:
        r=solve(sample,k,cl,timeout)
        if r is None: return ('timeout',k)
        if r: return k
        k+=1

def chif(sample):
    idx,par,let,lab,ch,d=dist(sample)
    V=list(range(len(par))); adj={v:set(u for u in V if d(u,v)) for v in V}
    res=[]
    def bk(R,P,X):
        if not P and not X: res.append(R);return
        for v in list(P):
            bk(R|{v},P-adj[v]-{v},X-adj[v]-{v}); P=P-{v}; X=X|{v}
    bk(frozenset(),set(V),set())
    A=np.zeros((len(V),len(res)))
    for j,I in enumerate(res):
        for v in I: A[v,j]=-1
    return linprog(np.ones(len(res)),A_ub=A,b_ub=-np.ones(len(V)),bounds=(0,None),method='highs').fun

def shuffles(u,v):
    if not u: yield v; return
    if not v: yield u; return
    for r in shuffles(u[1:],v): yield (u[0],)+r
    for r in shuffles(u,v[1:]): yield (v[0],)+r

def free_power2(A,sigma):
    L=max(len(w) for w in A); M=2*L; out={}
    for i in range(2):
        j=1-i
        for x,b in A.items():
            xi=tuple(i*sigma+a for a in x)
            for ly in range(0,M-len(x)+1):
                for y in itertools.product(range(sigma),repeat=ly):
                    yj=tuple(j*sigma+a for a in y)
                    for w in shuffles(xi,yj):
                        ww=w+(2*sigma+i,)
                        assert out.get(ww,b)==b
                        out[ww]=b
    return out

if __name__=='__main__':
    seed,N,L,sigma,TO=map(int,sys.argv[1:6])
    rng=random.Random(seed)
    allw=[w for l in range(0,L+1) for w in itertools.product(range(sigma),repeat=l)]
    tried=0; inf=0
    while tried<N:
        ws=rng.sample(allw,rng.randint(3,7)); np_=rng.randint(1,len(ws)-1)
        A={w:(i<np_) for i,w in enumerate(ws)}
        s=minsep(A)
        if s<3: continue
        cf=chif(A)
        tried+=1
        if cf>=s-1e-9: print('forced',s,cf,flush=True); continue
        inf+=1
        P=free_power2(A,sigma)
        t=time.time()
        r=solve(P,s*s-1,clique_of(P),TO)
        print('INFO sep',s,'chif %.3f'%cf,'|P|',len(P),'sat(s^2-1)=',r,'%.1fs'%(time.time()-t),A,flush=True)
        if r: print('COUNTEREXAMPLE',A,flush=True)
