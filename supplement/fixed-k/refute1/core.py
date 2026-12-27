# Independent from-scratch PFDM solver (refuter #1).
# Filter: dict with V0 (frozenset), trans: dict (v,y)->set of v', col: dict v->frozenset, Y: list, C: set
from pysat.solvers import Cadical153
import itertools, random

def post(F,S,y):
    out=set()
    for v in S: out|=F['trans'].get((v,y),set())
    return frozenset(out)

def reach(F):
    S0=frozenset(F['V0']); seen={S0:0}; order=[S0]; i=0; succ={}
    while i<len(order):
        S=order[i]; i+=1
        for y in F['Y']:
            T=post(F,S,y)
            if T:
                if T not in seen: seen[T]=len(order); order.append(T)
                succ[(S,y)]=T
    return order,succ

def Cof(F,S):
    out=set()
    for v in S: out|=F['col'][v]
    return out

def sim_exists(F,k,maxreach=20000):
    order,succ=reach(F)
    if len(order)>maxreach: raise Exception('too big')
    C=sorted(set().union(*[F['col'][v] for v in F['col']]),key=str)
    idx={}
    def var(key):
        if key not in idx: idx[key]=len(idx)+1
        return idx[key]
    s=Cadical153()
    s.add_clause([var(('x',order[0],0))])
    for j in range(k):
        s.add_clause([var(('o',j,c)) for c in C])
        for y in F['Y']:
            s.add_clause([var(('t',j,y,j2)) for j2 in range(k)])
    for S in order:
        cs=Cof(F,S)
        for j in range(k):
            for c in C:
                if c not in cs: s.add_clause([-var(('x',S,j)),-var(('o',j,c))])
            for y in F['Y']:
                if (S,y) in succ:
                    T=succ[(S,y)]
                    for j2 in range(k):
                        s.add_clause([-var(('x',S,j)),-var(('t',j,y,j2)),var(('x',T,j2))])
    r=s.solve(); s.delete(); return r

def minF(F,kmax=12):
    for k in range(1,kmax+1):
        if sim_exists(F,k): return k
    return None

def brute_sim(F,k):
    # exhaustive enumeration of complete deterministic single-output k-state machines, initial state 0
    order,succ=reach(F)
    C=sorted(set().union(*[F['col'][v] for v in F['col']]),key=str)
    Y=F['Y']
    for outs in itertools.product(C,repeat=k):
        for tr in itertools.product(range(k),repeat=k*len(Y)):
            d={(j,y):tr[j*len(Y)+yi] for j in range(k) for yi,y in enumerate(Y)}
            # BFS over product
            ok=True; seen={(order[0],0)}; st=[(order[0],0)]
            while st and ok:
                S,j=st.pop()
                if outs[j] not in Cof(F,S): ok=False;break
                for y in Y:
                    if (S,y) in succ:
                        p=(succ[(S,y)],d[(j,y)])
                        if p not in seen: seen.add(p); st.append(p)
            if ok: return True
    return False

def sat_cnf(nv,cls):
    s=Cadical153(bootstrap_with=[[ (l[0]+1) if l[1] else -(l[0]+1) for l in c] for c in cls]); r=s.solve(); s.delete(); return r

class Det:
    def __init__(s): s.trans={}; s.col={}; s.n=0; s.Y=set()
    def node(s,col): v=s.n; s.n+=1; s.col[v]=frozenset(col); return v
    def edge(s,u,y,v):
        assert (u,y) not in s.trans; s.trans[(u,y)]={v}; s.Y.add(y)
    def child(s,u,y,col):
        if (u,y) in s.trans: return next(iter(s.trans[(u,y)]))
        v=s.node(col); s.edge(u,y,v); return v
    def F(s,root=0): return {'V0':frozenset([root]),'trans':s.trans,'col':s.col,'Y':sorted(s.Y,key=str)}
