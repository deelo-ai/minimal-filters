import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def apta(res):
    nodes={w:i for i,(w,c) in enumerate(sorted(res,key=lambda x:len(x[0])))}
    lab={}
    for w,cnt in res:
        if 'o1' in cnt: lab[nodes[w]]=1
        elif 'o0' in cnt: lab[nodes[w]]=0
    par={}
    for w,i in nodes.items():
        if w: par[i]=(nodes[w[:-1]],w[-1])
    alph=sorted({w[-1] for w in nodes if w})
    return nodes,lab,par,alph

def suffix_maps(nodes,lab):
    inv={i:w for w,i in nodes.items()}
    sm={i:{} for i in inv}
    for i,l in lab.items():
        w=inv[i]
        for k in range(len(w)+1):
            sm[nodes[w[:k]]][w[k:]]=l
    return sm

def incons(a,b):
    if len(a)>len(b): a,b=b,a
    for s,l in a.items():
        if s in b and b[s]!=l: return True
    return False

def greedy_clique(sm, limit=4000):
    cand=sorted(sm, key=lambda i:-len(sm[i]))[:limit]
    best=[]
    for start in range(min(30,len(cand))):
        cl=[cand[start]]
        for v in cand:
            if v in cl: continue
            if all(incons(sm[v],sm[u]) for u in cl): cl.append(v)
        if len(cl)>len(best): best=cl
    return best

def solve(nodes,lab,par,alph,k,clique):
    pool=IDPool()
    X=lambda n,s: pool.id(('x',n,s))
    Tt=lambda s,y,t: pool.id(('t',s,y,t))
    A=lambda s: pool.id(('a',s))
    cl=[]
    N=len(nodes)
    if len(clique)>k: return False
    for n in range(N):
        cl.append([X(n,s) for s in range(k)])
        for s in range(k):
            for t in range(s+1,k): cl.append([-X(n,s),-X(n,t)])
    for s in range(k):
        for y in alph:
            cl.append([Tt(s,y,t) for t in range(k)])
            for t in range(k):
                for u in range(t+1,k): cl.append([-Tt(s,y,t),-Tt(s,y,u)])
    for n,(p,y) in par.items():
        for s in range(k):
            for t in range(k):
                cl.append([-X(p,s),-Tt(s,y,t),X(n,t)])
    for n,l in lab.items():
        for s in range(k):
            cl.append([-X(n,s), A(s) if l else -A(s)])
    for j,n in enumerate(clique): cl.append([X(n,j)])
    with Cadical153(bootstrap_with=cl) as S:
        return S.solve()

def min_sep(res, lo=1, hi=None):
    nodes,lab,par,alph=apta(res)
    sm=suffix_maps(nodes,lab)
    clique=greedy_clique(sm)
    k=max(lo,len(clique),1)
    while True:
        if solve(nodes,lab,par,alph,k,clique): return k,len(clique),len(nodes)
        k+=1
        if hi and k>hi: return None,len(clique),len(nodes)
