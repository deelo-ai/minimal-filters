from core import *
def m(L):  # L=(i,b): literal X_i if b else not X_i ; letter of not L
    i,b=L; return ('xb',i) if b else ('x',i)
def thm3_sample(N,clauses):
    P=[()]+[(('x',i),('y',i)) for i in range(N)]
    Ng=[(('z',),)]
    for i in range(N): Ng+= [(('z',),('x',i)),(('z',),('xb',i)),(('xb',i),('y',i))]
    for K in clauses: Ng.append(tuple(m(L) for L in K))
    return P,Ng
def prefix_tree(P,Ng,unl=('+','-'),allcol=None):
    T=Det(); root=T.node(unl); lab={}
    def ins(s):
        v=root
        for a in s: v=T.child(v,a,unl)
        return v
    nodes={}
    for s in P:
        v=ins(s); assert lab.get(v,'+')=='+',('conflict',s); lab[v]='+'; nodes[s]=v
    for s in Ng:
        v=ins(s); assert lab.get(v,'-')=='-',('conflict',s); lab[v]='-'; nodes[s]=v
    for v,l in lab.items(): T.col[v]=frozenset([l])
    if allcol is not None:
        for v in T.col: T.col[v]=frozenset(allcol)
    return T,root,nodes
def thm3(N,clauses):
    P,Ng=thm3_sample(N,clauses); T,root,_=prefix_tree(P,Ng); return T.F(root)
def thm5(N,clauses):
    P,Ng=thm3_sample(N,clauses)
    T,root,nodes=prefix_tree(P,Ng,allcol=('-',))
    cnt=[0]
    def gad(a,b):
        g=('g',cnt[0]); cnt[0]+=1
        T.child(a,g,('+',)); T.child(b,g,('-',))
    for s in Ng: gad(nodes[s],root)
    for s in P:
        if s==(): continue
        w=T.child(root,('h',s),('-',)); gad(nodes[s],w); gad(root,w)
    return T.F(root)
def pad(F,tag):
    F2={'V0':frozenset([('iota',tag)]),'trans':dict(F['trans']),'col':dict(F['col']),'Y':list(F['Y'])+[('$',tag)]}
    F2['col'][('iota',tag)]=frozenset([('#',tag)])
    F2['trans'][(('iota',tag),('$',tag))]=set(F['V0'])
    return F2
def rand_cnf(N,M,rng,width=3):
    cl=[]
    for _ in range(M):
        w=rng.randint(1,width); vs=rng.sample(range(N),min(w,N))
        cl.append([(i,rng.random()<0.5) for i in vs])
    return cl
def cnf_sat(N,cl):
    return sat_cnf(N,[[ (i,b) for (i,b) in K] for K in cl])
