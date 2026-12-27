# Independent re-implementation of Construction G (README.md 5.2), YES simulator (5.5),
# exact m(G) by my own SAT encoding (cover-style, allows splitting info states), tau(P^k).
import random, itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def rand_nfa(rng, nq, dens):
    Q=list(range(nq)); I={q for q in Q if rng.random()<0.5} or {0}
    D={}
    for q in Q:
        for s in '01#':
            D[(q,s)]={p for p in Q if rng.random()<dens}
    F={q for q in Q if rng.random()<0.5} or {rng.randrange(nq)}
    return (Q,I,D,F)

def run(N,s,start=None):
    Q,I,D,F=N; S=set(I) if start is None else set(start)
    for c in s:
        S=set().union(*[D[(q,c)] for q in S]) if S else set()
    return S

def table(Ns,l,L):
    U=[''.join(t) for t in itertools.product('01',repeat=l)]
    X=[''.join(t) for t in itertools.product('01',repeat=L)]
    A={(v,x):frozenset(k for k,N in enumerate(Ns) if run(N,v+'#'+x)&N[3]) for v in U for x in X}
    return U,X,A

def rand_box(rng):
    while True:
        l=rng.choice([1,2]); L=rng.choice([1,2]); r=rng.choice([2,3])
        Ns=[rand_nfa(rng,rng.choice([1,2,3]),rng.choice([0.3,0.5])) for _ in range(r)]
        U,X,A=table(Ns,l,L)
        if all(A[k] for k in A): return l,L,Ns,U,X,A

def bitlen(n): return n.bit_length()

def buildG(l,L,Ns,k):
    lam=bitlen(k-1); code=lambda j: format(j,'0%db'%lam) if lam else ''
    V={}; col={}; E={}; init=set()
    def v(name,c='e'):
        if name not in V: V[name]=len(V); col[V[name]]=c
        return V[name]
    def e(a,s,b): E.setdefault((a,s),set()).add(b)
    r=len(Ns)
    for K,(Q,I,D,F) in enumerate(Ns):
        h=v(('h',K),'a%d'%K)
        for i in range((k-1)*l+1): v(('s',K,i))
        init.add(V[('s',K,0)])
        for i in range((k-1)*l):
            for b in '01': e(V[('s',K,i)],b,V[('s',K,i+1)])
        DI=lambda S,b: set().union(*[D[(q,b)] for q in S]) if S else set()
        def hashtgt(K,j,p):
            return v(('chk',K,j,0,p)) if lam>0 else v(('run',K,0,p))
        for j in range(k):
            for b in '01':
                for q in DI(I,b): e(V[('s',K,j*l)],b,v(('blk',K,j,1,q)))
            for i in range(1,l):
                for q in Q:
                    for b in '01':
                        for q2 in D[(q,b)]: e(v(('blk',K,j,i,q)),b,v(('blk',K,j,i+1,q2)))
            for q in Q:
                src=[v(('blk',K,j,l,q))]
                if j<k-1:
                    a=v(('aft',K,j,q))
                    for b in '01': e(src[0],b,a); e(a,b,a)
                    src.append(a)
                for s0 in src:
                    for p in D[(q,'#')]: e(s0,'#',hashtgt(K,j,p))
            for d in range(lam):
                for p in Q:
                    nxt=v(('chk',K,j,d+1,p)) if d+1<lam else v(('run',K,0,p))
                    e(v(('chk',K,j,d,p)),code(j)[d],nxt)
        for i in range(L):
            for q in Q:
                for b in '01':
                    if i<L-1:
                        for q2 in D[(q,b)]: e(v(('run',K,i,q)),b,v(('run',K,i+1,q2)))
                    else:
                        if D[(q,b)]&F: e(v(('run',K,i,q)),b,h)
    if k<2**lam:
        vs=v('vskip'); init.add(vs)
        for b in '01': e(vs,b,vs)
        ck=code(k)
        def cmpn(t,d): return v(('W',0)) if d==lam else v((t,d))
        e(vs,'#',cmpn('E',0))
        for d in range(lam):
            for b in '01':
                if b>ck[d]: e(cmpn('E',d),b,cmpn('G',d+1))
                elif b==ck[d]: e(cmpn('E',d),b,cmpn('E',d+1))
                e(cmpn('G',d),b,cmpn('G',d+1))
        for i in range(L):
            for b in '01':
                if i<L-1: e(v(('W',i)),b,v(('W',i+1)))
                else:
                    for K in range(r): e(v(('W',i)),b,V[('h',K)])
    return V,col,E,init,lam

def determinize(col,E,init):
    S0=frozenset(init); idx={S0:0}; L=[S0]; T={}
    i=0
    while i<len(L):
        S=L[i]
        for s in '01#':
            S2=frozenset(set().union(*[E.get((a,s),set()) for a in S]))
            if S2:
                if S2 not in idx: idx[S2]=len(L); L.append(S2)
                T[(i,s)]=idx[S2]
        i+=1
    C=[frozenset(col[a] for a in S) for S in L]
    return L,T,C

def sat_sim(nD,T,C,m,timeout=None):
    pool=IDPool(); x=lambda S,q: pool.id(('x',S,q)); t=lambda q,s,p: pool.id(('t',q,s,p))
    cols=sorted(set().union(*C)); c=lambda q,g: pool.id(('c',q,g))
    cl=[[x(0,0)]]
    for q in range(m):
        cl+= CardEnc.equals([c(q,g) for g in cols],1,vpool=pool,encoding=EncType.pairwise).clauses
        for s in '01#':
            cl+= CardEnc.atmost([t(q,s,p) for p in range(m)],1,vpool=pool,encoding=EncType.pairwise).clauses
    for S in range(nD):
        for q in range(m):
            for g in cols:
                if g not in C[S]: cl.append([-x(S,q),-c(q,g)])
            for s in '01#':
                if (S,s) in T:
                    S2=T[(S,s)]
                    cl.append([-x(S,q)]+[t(q,s,p) for p in range(m)])
                    for p in range(m): cl.append([-x(S,q),-t(q,s,p),x(S2,p)])
    with Cadical153(bootstrap_with=cl) as sv:
        return sv.solve()

def exact_m(nD,T,C,lo,hi):
    # smallest m in [lo,hi] satisfiable (assumes hi satisfiable)
    m=lo
    while m<=hi:
        if sat_sim(nD,T,C,m): return m
        m+=1
    return None

def shareable(A,X,S):
    return all(frozenset.intersection(*[A[(v,x)] for v in S]) for x in X) if S else True

def tau_partition(U,X,A):
    for c in range(1,len(U)+1):
        for g in itertools.product(range(c),repeat=len(U)):
            if all(shareable(A,X,[u for u,gg in zip(U,g) if gg==cc]) for cc in range(c)):
                return c,dict(zip(U,g))

def tau_power(U,X,A,k):
    # min #classes partitioning U^k with all projections shareable (Lemma 7.4b), via SAT
    nonsh=[T for n in range(2,len(U)+1) for T in itertools.combinations(U,n)
           if not shareable(A,X,T) and all(shareable(A,X,T2) for T2 in itertools.combinations(T,n-1))]
    Uk=list(itertools.product(U,repeat=k))
    for c in range(1,len(Uk)+1):
        pool=IDPool(); y=lambda u,cc: pool.id(('y',u,cc)); z=lambda cc,j,v: pool.id(('z',cc,j,v))
        cl=[[y(u,cc) for cc in range(min(c,i+1))] for i,u in enumerate(Uk)]
        for u in Uk:
            for cc in range(c):
                for j in range(k): cl.append([-y(u,cc),z(cc,j,u[j])])
        for cc in range(c):
            for j in range(k):
                for T in nonsh: cl.append([-z(cc,j,v) for v in T])
        with Cadical153(bootstrap_with=cl) as sv:
            if sv.solve(): return c

def check_sim(l,L,k,lam,r,U,X,A,g,c,Dl,T,C):
    # my own reading of F'_g (Lemma 5.5); explore product with determinization
    def T_out(gam,y):
        j=int(y[:lam],2) if lam else 0; x=y[lam:]
        if j>=k: return 0
        cls=[v for v in U if g[v]==gam[j]]
        if not cls: return 0
        I=frozenset.intersection(*[A[(v,x)] for v in cls]); return min(I)
    def step(st,s):
        if st[0]=='R':
            _,cl,p=st; n=len(cl)*l+len(p)
            if s=='#': return ('P',tuple(list(cl)+[0]*(k-len(cl))),'')
            if n<k*l:
                p2=p+s
                if len(p2)==l: return ('R',cl+(g[p2],),'')
                return ('R',cl,p2)
            return ('O',cl[:k-1])
        if st[0]=='O':
            if s=='#': return ('P',tuple(list(st[1])+[0]*(k-len(st[1]))),'')
            return st
        if st[0]=='P':
            if s=='#': return None
            y=st[2]+s
            if len(y)==lam+L: return ('H',T_out(st[1],y))
            return ('P',st[1],y)
        return None
    def colour(st): return 'a%d'%st[1] if st[0]=='H' else 'e'
    s0=('R',(),''); seen={(0,s0)}; stack=[(0,s0)]; sims={s0}
    while stack:
        S,st=stack.pop()
        if colour(st) not in C[S]: return False,'colour',S,st
        for s in '01#':
            if (S,s) in T:
                st2=step(st,s)
                if st2 is None: return False,'undefined',S,st,s
                sims.add(st2)
                if (T[(S,s)],st2) not in seen: seen.add((T[(S,s)],st2)); stack.append((T[(S,s)],st2))
    return True,len(sims)

def Yb(l,L,k,r,c,lam):
    return sum(c**(i//l)*2**(i%l) for i in range(k*l+1))+c**(k-1)+c**k*(2**(lam+L)-1)+r

if __name__=='__main__':
    seed=int(sys.argv[1]); n=int(sys.argv[2]); kmax=int(sys.argv[3]); exact=sys.argv[4]=='exact'
    rng=random.Random(seed); stats={}
    for it in range(n):
        l,L,Ns,U,X,A=rand_box(rng); k=rng.randint(1,kmax); r=len(Ns)
        V,col,E,init,lam=buildG(l,L,Ns,k)
        Dl,T,C=determinize(col,E,init)
        # table check: strings u#jx
        tc,g=tau_partition(U,X,A)
        ok=check_sim(l,L,k,lam,r,U,X,A,g,tc,Dl,T,C)
        if not ok[0]: print('SIM FAIL',it,ok); stats['simfail']=stats.get('simfail',0)+1; continue
        yb=Yb(l,L,k,r,max(tc,1),lam)
        assert ok[1]<=yb, (ok[1],yb)
        tp=tau_power(U,X,A,k) if len(U)**k<=16 else None
        line=dict(it=it,l=l,L=L,k=k,r=r,tau=tc,tauk=tp,V=len(V),D=len(Dl),sim=ok[1],Yb=yb)
        if exact and tp is not None and len(Dl)<=400:
            m=exact_m(len(Dl),T,C,1,ok[1]); line['m']=m
            assert m is not None and m>=tp, line
            stats['exact']=stats.get('exact',0)+1
        print(line); stats['ok']=stats.get('ok',0)+1
    print('STATS',stats)
