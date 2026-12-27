"""Refuter-3 independent code: filters, Det(F), exact min simulator via SAT on product."""
import itertools
from pysat.solvers import Cadical153

class Flt:
    def __init__(s, Y, edges, col, V0):
        # edges: iterable of (u,y,v); col: dict vertex->colour ; V0 iterable
        s.Y=list(Y); s.col=dict(col); s.V0=frozenset(V0); s.succ={}
        for u,y,v in edges: s.succ.setdefault((u,y),set()).add(v)
        s.V=set(col)
    def post(s,S,y):
        o=set()
        for v in S: o|=s.succ.get((v,y),set())
        return frozenset(o)

def det(F):
    idx={F.V0:0}; cl=[F.V0]; tr={}; i=0
    while i<len(cl):
        for y in F.Y:
            T=F.post(cl[i],y)
            if T:
                if T not in idx: idx[T]=len(cl); cl.append(T)
                tr[(i,y)]=idx[T]
        i+=1
    return cl,tr

def outs(F,S): return frozenset(F.col[v] for v in S)

def sat_sim(F,k,cl=None,tr=None):
    """exists deterministic (partial) F' with k states output-simulating F?"""
    if cl is None: cl,tr=det(F)
    cols=sorted(set(F.col.values()))
    n=[0]
    def nv(): n[0]+=1; return n[0]
    r={(q,c):nv() for q in range(k) for c in range(len(cl))}
    d={(q,y,p):nv() for q in range(k) for y in F.Y for p in range(k)}
    o={(q,a):nv() for q in range(k) for a in cols}
    C=[[r[0,0]]]
    for q in range(k):
        for y in F.Y:
            for p1,p2 in itertools.combinations(range(k),2): C.append([-d[q,y,p1],-d[q,y,p2]])
        for a,b in itertools.combinations(cols,2): C.append([-o[q,a],-o[q,b]])
        for c in range(len(cl)):
            C.append([-r[q,c]]+[o[q,a] for a in outs(F,cl[c])])
            for y in F.Y:
                if (c,y) in tr:
                    c2=tr[c,y]
                    C.append([-r[q,c]]+[d[q,y,p] for p in range(k)])
                    for p in range(k): C.append([-r[q,c],-d[q,y,p],r[p,c2]])
    with Cadical153(bootstrap_with=C) as s: return s.solve()

def minsim(F,lo=1,hi=None):
    cl,tr=det(F)
    k=lo
    while not sat_sim(F,k,cl,tr): k+=1
    return k

def is_sso(F):
    cl,_=det(F); return all(len(outs(F,S))==1 for S in cl)

def badrel(F):
    V=list(F.V); B=set((u,v) for u in V for v in V if F.col[u]!=F.col[v])
    ch=True
    while ch:
        ch=False
        for u in V:
            for v in V:
                if (u,v) in B: continue
                for y in F.Y:
                    if any((a,b) in B for a in F.succ.get((u,y),()) for b in F.succ.get((v,y),())):
                        B.add((u,v)); ch=True; break
    return B
