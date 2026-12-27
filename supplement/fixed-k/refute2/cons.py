import itertools, random
def tree_filter(pos,neg,both=('+','-')):
    nodes={()}
    for s in list(pos)+list(neg):
        for i in range(len(s)+1): nodes.add(tuple(s[:i]))
    trans={}; col={}; Y=set()
    for n in nodes:
        if n:
            trans[(n[:-1],n[-1])]=frozenset([n]); Y.add(n[-1])
        if n in pos and n in neg: raise ValueError('overlap')
        col[n]=frozenset(['+']) if n in pos else frozenset(['-']) if n in neg else frozenset(both)
    return ({()},trans,col,sorted(Y))

def mlet(L):  # literal +i / -i ; letter of negation
    i=abs(L); return ('xb',i) if L>0 else ('x',i)

def thm3_sample(N,clauses):
    pos={()}; neg={(('z',),)}
    pos=set([()]); neg=set([(('z',0),)])
    for i in range(1,N+1):
        pos.add((('x',i),('y',i)))
        neg.add((('z',0),('x',i))); neg.add((('z',0),('xb',i))); neg.add((('xb',i),('y',i)))
    for cl in clauses:
        neg.add(tuple(mlet(L) for L in cl))
    return pos,neg

def thm3(N,clauses):
    p,n=thm3_sample(N,clauses); return tree_filter(p,n)

def thm5(N,clauses):
    P,Nn=thm3_sample(N,clauses)
    V0,trans,col,Y=tree_filter(P,Nn)
    trans=dict(trans); col={v:frozenset(['-']) for v in col}; Y=set(Y)
    g=[0]
    def gad(a,b):
        g[0]+=1; y=('g',g[0]); Y.add(y)
        la=('leaf',g[0],'a'); lb=('leaf',g[0],'b')
        trans[(a,y)]=frozenset([la]); trans[(b,y)]=frozenset([lb])
        col[la]=frozenset(['+']); col[lb]=frozenset(['-'])
    R=()
    for s in Nn: gad(s,R)
    for s in P:
        if s==R: continue
        h=('h',s); Y.add(h); w=('w',s); trans[(R,h)]=frozenset([w]); col[w]=frozenset(['-'])
        gad(s,w); gad(R,w)
    return (V0,trans,col,sorted(Y,key=str))

def pad(F):
    V0,trans,col,Y=F
    trans=dict(trans); col=dict(col)
    iota=('iota',len(col)); col[iota]=frozenset([('#',len(col))])
    trans[(iota,'$')]=frozenset(V0)
    return ({iota},trans,col,list(Y)+['$'])

def TG(n,edges):
    trans={}; col={'rho':frozenset([1,2])}
    for u in range(n):
        trans[('rho',('a',u))]=frozenset([('x',u)]); col[('x',u)]=frozenset([1,2])
    for e,(u,w) in enumerate(edges):
        trans[(('x',u),('y',e))]=frozenset([('lp',e)]); col[('lp',e)]=frozenset([1])
        trans[(('x',w),('y',e))]=frozenset([('lm',e)]); col[('lm',e)]=frozenset([2])
    Y=[('a',u) for u in range(n)]+[('y',e) for e in range(len(edges))]
    return ({'rho'},trans,col,Y)

def FG(n,edges,so=False):
    l=2
    while True:
        fam=list(itertools.combinations(range(l),l//2))
        if len(fam)>=n: break
        l+=1
    phi=[frozenset(fam[i]) for i in range(n)]
    trans={}
    for u in range(n): trans[('r',('a',u))]=frozenset(('b',i) for i in phi[u])
    for e,(u,w) in enumerate(edges):
        A,W=phi[u],phi[w]
        for i in range(l):
            if i in A and i not in W: trans[(('b',i),('y',e))]=frozenset(['P'])
            elif i in W and i not in A: trans[(('b',i),('y',e))]=frozenset(['M'])
            elif i not in A and i not in W: trans[(('b',i),('y',e))]=frozenset(['P','M'])
    if so: col={'r':frozenset([1]),'P':frozenset([1]),'M':frozenset([2])}; col.update({('b',i):frozenset([2]) for i in range(l)})
    else: col={'r':frozenset([1,2]),'P':frozenset([1]),'M':frozenset([2])}; col.update({('b',i):frozenset([1,2]) for i in range(l)})
    Y=[('a',u) for u in range(n)]+[('y',e) for e in range(len(edges))]
    return ({'r'},trans,col,Y), l+3

def k1(N,clauses):
    trans={}; col={}
    for i in range(N+1): col[('g',i)]=frozenset(['G'])
    col['beta']=frozenset(['B']); col['gam']=frozenset(['G'])
    Y=[('y',i,b) for i in range(1,N+1) for b in (0,1)]+['z']
    for i in range(1,N+1):
        for b in (0,1): trans[(('g',i-1),('y',i,b))]=frozenset([('g',i)])
    trans[(('g',N),'z')]=frozenset(['beta'])
    for j,cl in enumerate(clauses):
        c=('c',j); col[c]=frozenset(['G'])
        for i in range(1,N+1):
            for b in (0,1):
                sat=(i in cl and b==1) or (-i in cl and b==0)
                if not sat: trans[(c,('y',i,b))]=frozenset([c])
        trans[(c,'z')]=frozenset(['gam'])
    V0={('g',0)}|{('c',j) for j in range(len(clauses))}
    return (V0,trans,col,Y)

def chi(n,edges):
    for k in range(1,n+1):
        for c in itertools.product(range(k),repeat=n):
            if all(c[u]!=c[w] for u,w in edges): return k
    return 0

def sat(N,clauses):
    for a in itertools.product((0,1),repeat=N):
        if all(any((L>0 and a[abs(L)-1]) or (L<0 and not a[abs(L)-1]) for L in cl) for cl in clauses): return True
    return False

def rand_cnf(N,M,rng,maxlen=3):
    cls=[]
    for _ in range(M):
        ln=rng.randint(1,maxlen)
        vs=[rng.randint(1,N) for _ in range(ln)]
        cls.append(tuple(v if rng.random()<.5 else -v for v in vs))
    return cls
