import itertools, random
from core import Filt
P_,M_=frozenset(['+']),frozenset(['-']); B_=frozenset(['+','-'])
def lit_letter_neg(L):  # m(L): letter of not L. L=(i,sign) sign True = X_i
    i,sg=L; return ('xb',i) if sg else ('x',i)
def thm3_sample(N,clauses):
    pos=[()]+[(('x',i),('y',i)) for i in range(N)]
    neg=[(('z',),)]+[(('z',),('x',i)) for i in range(N)]+[(('z',),('xb',i)) for i in range(N)]+[(('xb',i),('y',i)) for i in range(N)]
    for K in clauses: neg.append(tuple(lit_letter_neg(L) for L in K))
    return pos,neg
def prefix_tree(pos,neg,default=B_,poscol=P_,negcol=M_):
    nodes={():default}; tr={}
    for w in pos+neg:
        for i in range(1,len(w)+1):
            p=w[:i]
            if p not in nodes: nodes[p]=default
            tr[(w[:i-1],w[i-1])]={p}
    lab={}
    for w in pos: lab.setdefault(w,set()).add('+')
    for w in neg: lab.setdefault(w,set()).add('-')
    for w,l in lab.items():
        assert len(l)==1,("conflict",w)
        nodes[w]=poscol if '+' in l else negcol
    return nodes,tr
def thm3_filter(N,clauses):
    nodes,tr=prefix_tree(*thm3_sample(N,clauses))
    return Filt([()],tr,nodes)
def thm5_filter(N,clauses):
    pos,neg=thm3_sample(N,clauses)
    nodes,tr=prefix_tree(pos,neg,default=M_,poscol=M_,negcol=M_)
    cnt=[0]
    def gad(a,b):
        cnt[0]+=1; g=('g',cnt[0])
        nodes[a+(g,)]=P_; nodes[b+(g,)]=M_
        tr[(a,g)]={a+(g,)}; tr[(b,g)]={b+(g,)}
    R=()
    for s in neg: gad(s,R)
    for s in pos:
        if s==R: continue
        h=('h',s); w=(h,); nodes[w]=M_; tr[(R,h)]={w}
        gad(s,w); gad(R,w)
    return Filt([R],tr,nodes)
def sat_bf(N,clauses):
    for a in itertools.product([False,True],repeat=N):
        if all(any(a[i]==sg for i,sg in K) for K in clauses): return True
    return False
def rand_cnf(N,M,rng,width=3):
    cl=[]
    for _ in range(M):
        w=rng.randint(1,width); vs=rng.sample(range(N),min(w,N))
        cl.append(tuple((i,rng.random()<.5) for i in vs))
    return cl
def pad(F):
    tr=dict(F.tr); col=dict(F.col); iota=('iota',)
    tr[(iota,'$')]=set(F.V0); col[iota]={'#'}
    return Filt([iota],tr,col,Y=F.Y+['$'])
def chi(n,E):
    for k in range(1,n+1):
        for a in itertools.product(range(k),repeat=n):
            if all(a[u]!=a[w] for u,w in E): return k
    return 0
def colfilter(n,E,so=False):
    l=1
    from math import comb
    while comb(l,l//2)<n: l+=1
    codes=list(itertools.combinations(range(l),l//2))[:n]
    tr={}; col={}
    col['r']={'1'} if so else {'1','2'}
    for i in range(l): col[('b',i)]={'2'} if so else {'1','2'}
    col['P']={'1'}; col['M']={'2'}
    for u in range(n): tr[('r',('a',u))]={('b',i) for i in codes[u]}
    for ei,(u,w) in enumerate(E):
        A=set(codes[u]); W=set(codes[w]); y=('y',ei)
        for i in range(l):
            T=set()
            if i in A and i not in W: T={'P'}
            elif i in W and i not in A: T={'M'}
            elif i not in A and i not in W: T={'P','M'}
            if T: tr[(('b',i),y)]=T
    return Filt(['r'],tr,col,Y=[('a',u) for u in range(n)])
def k1filter(N,clauses):
    tr={}; col={}
    for i in range(N+1): col[('g',i)]={'G'}
    for i in range(N):
        for b in (0,1): tr[(('g',i),('y',i,b))]={('g',i+1)}
    tr[(('g',N),'z')]={'beta'}; col['beta']={'B'}; col['gam']={'G'}
    for j,K in enumerate(clauses):
        c=('c',j); col[c]={'G'}; tr[(c,'z')]={'gam'}
        for i in range(N):
            for b in (0,1):
                if not any(ii==i and sg==bool(b) for ii,sg in K):
                    tr[(c,('y',i,b))]={c}
    return Filt([('g',0)]+[('c',j) for j in range(len(clauses))],tr,col)
