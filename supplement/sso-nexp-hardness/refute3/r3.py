# Independent re-implementation of the sso-hard construction, written from PROOF.md text only.
import itertools, random, sys, time
from collections import defaultdict
from pysat.solvers import Cadical153
from pysat.card import CardEnc

class Filt:
    def __init__(s):
        s.col={}; s.tr=defaultdict(set); s.init=set(); s.Y=set()
    def v(s,name,c): s.col[name]=c; return name
    def e(s,a,y,b): s.tr[(a,y)].add(b); s.Y.add(y)
    def post(s,S,y):
        out=set()
        for v in S: out|=s.tr.get((v,y),set())
        return frozenset(out)
    def run(s,w):
        S=frozenset(s.init)
        for y in w: S=s.post(S,y)
        return S

def build(l,T,A,r0,Forb,Bad):
    # A: dict (r,a)->r'
    F=Filt(); R=sorted(set(r for (r,a) in A)|set(A.values())|{r0})
    d=lambda j:('d',j)
    for j in range(l+1): F.v(('t',j),d(j))
    F.init={('t',0)}
    for j in range(1,l+1):
        for i in range(1,j+1):
            for a in (0,1): F.v(('m',i,a,j),d(j))
    for i in range(1,l+1):
        for a in (0,1): F.v(('mp',i,a),d(l))
    F.v('qp',d(l))
    for j in range(l+1): F.v(('sD',j),d(j))
    for j in range(1,l+1):
        for i in range(1,j+1):
            for a in (0,1): F.v(('mD',i,a,j),d(j))
    for t in range(T):
        for r in R:
            for j in range(l): F.v(('p',t,r,j),d(j))
            F.v(('tau',t,r),d(l))
            for k in range(1,l+1): F.v(('tag',t,r,k),d(l))
    for io in range(T-1):
        for j in range(l+1): F.v(('sJ',io,j),d(j))
    for j in range(1,l+1):
        for i in range(1,j+1):
            for a in (0,1): F.v(('mJ',i,a,j),d(j))
    F.v('u',d(l))
    sinks=['o0','o1','X0','X1','Z0','Z1','K0','K1','Mmain','MU','Su']+[('MJ',io) for io in range(T-1)]+[('MD',t) for t in range(T)]
    assert len(sinks)==2*T+10
    for x in sinks: F.v(x,('sink',x))
    q=('t',l)
    # M1
    for j in range(l):
        for a in (0,1):
            F.e(('t',j),a,('t',j+1)); F.e(('t',j),a,('m',j+1,a,j+1))
            for i in range(1,j+1):
                for a2 in (0,1): F.e(('m',i,a2,j),a,('m',i,a2,j+1))
    # M2
    for i in range(1,l+1):
        for a in (0,1):
            for k in range(1,l+1): F.e(('m',i,a,l),('f',k),('mp',i,a^(1 if i==k else 0)))
    for k in range(1,l+1): F.e(q,('f',k),'qp')
    # M3
    for j in range(1,l+1):
        for i in range(1,j+1):
            for a in (0,1): F.e(('m',i,a,j),('s',i),'o%d'%a)
    for i in range(1,l+1):
        for a in (0,1): F.e(('mp',i,a),('s',i),'o%d'%a)
    for j in range(l+1): F.e(('t',j),'mu','Mmain')
    F.e('qp','mu','Mmain'); F.e(q,'kap','K1')
    # D1
    for t in range(T):
        F.e(('t',0),('D',t),('sD',0)); F.e(('t',0),('D',t),('p',t,r0,0))
    for j in range(l):
        for a in (0,1):
            F.e(('sD',j),a,('sD',j+1)); F.e(('sD',j),a,('mD',j+1,a,j+1))
            for i in range(1,j+1):
                for a2 in (0,1): F.e(('mD',i,a2,j),a,('mD',i,a2,j+1))
            for t in range(T):
                for r in R:
                    r2=A[(r,a)]
                    if j+1<l: F.e(('p',t,r,j),a,('p',t,r2,j+1))
                    else: F.e(('p',t,r,j),a,('tau',t,r2))
    # D2
    for j in range(1,l+1):
        for i in range(1,j+1):
            for a in (0,1): F.e(('mD',i,a,j),('s',i),'o%d'%a)
    for t in range(T):
        for r in R:
            for j in range(l): F.e(('p',t,r,j),'mu',('MD',t))
    # D3, D4
    for t in range(T):
        for r in R:
            for k in range(1,l+1): F.e(('tau',t,r),('f',k),('tag',t,r,k))
            for t2 in range(T): F.e(('tau',t,r),('xi',t2),'Z1' if t2==t else 'Z0')
            F.e(('tau',t,r),('zeta',t,r),'X1')
            if (t,r) in Bad: F.e(('tau',t,r),'kap','K0')
    for (t,r,s_,r2,k) in Forb:
        F.e(('tag',s_,r2,k),('zeta',t,r),'X0')
    # J
    for io in range(T-1):
        F.e(('t',0),('J',io),('sJ',io,0))
        for j in range(l):
            for a in (0,1): F.e(('sJ',io,j),a,('sJ',io,j+1))
        for j in range(l+1): F.e(('sJ',io,j),'mu',('MJ',io))
    for j in range(l):
        for a in (0,1):
            for io in range(T-1): F.e(('sJ',io,j),a,('mJ',j+1,a,j+1))
            for i in range(1,j+1):
                for a2 in (0,1): F.e(('mJ',i,a2,j),a,('mJ',i,a2,j+1))
    for j in range(1,l+1):
        for i in range(1,j+1):
            for a in (0,1): F.e(('mJ',i,a,j),('s',i),'o%d'%a)
    # U
    F.e(('t',0),'ups','u'); F.e('u','mu','MU'); F.e('u',('s',1),'Su')
    for x in sinks: F.e(('t',0),('om',x),x)
    # ensure zeta symbols exist for all (t,r)
    K=[]
    for j in range(l+1):
        for p in itertools.product((0,1),repeat=j): K.append(tuple(p))
    for io in range(T-1):
        for j in range(l+1):
            for p in itertools.product((0,1),repeat=j): K.append((('J',io),)+tuple(p))
    for t in range(T):
        for j in range(l):
            for p in itertools.product((0,1),repeat=j): K.append((('D',t),)+tuple(p))
    K.append(('ups',))
    for x in sinks: K.append((('om',x),))
    return F,K,3*T*2**l+11

def reach_sets(F):
    S0=frozenset(F.init); seen={S0:()}; st=[S0]
    Ys=sorted(F.Y,key=repr)
    while st:
        S=st.pop()
        for y in Ys:
            S2=F.post(S,y)
            if S2 and S2 not in seen: seen[S2]=seen[S]+(y,); st.append(S2)
    return seen

def is_sso(F):
    return all(len({F.col[v] for v in S})==1 for S in reach_sets(F))

def conflict(F,A,B):
    # do sets A,B conflict? BFS on pairs
    Ys=sorted(F.Y,key=repr)
    start=[(a,b) for a in A for b in B]; seen=set(start); st=list(start)
    while st:
        a,b=st.pop()
        if F.col[a]!=F.col[b]: return True
        for y in Ys:
            for a2 in F.tr.get((a,y),()):
                for b2 in F.tr.get((b,y),()):
                    if (a2,b2) not in seen: seen.add((a2,b2)); st.append((a2,b2))
    return False

def sat_sim(F,k,K=None,timeout=None):
    V=sorted(F.col,key=repr); vi={v:i for i,v in enumerate(V)}
    Ys=sorted(F.Y,key=repr); C=sorted(set(F.col.values()),key=repr)
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    p={(v,q):nv() for v in V for q in range(k)}
    d={(q,y,r):nv() for q in range(k) for y in Ys for r in range(k)}
    cv={(q,c):nv() for q in range(k) for c in C}
    cl=[]
    for q in range(k):
        cl.append([cv[(q,c)] for c in C])
        for c1,c2 in itertools.combinations(C,2): cl.append([-cv[(q,c1)],-cv[(q,c2)]])
        for y in Ys:
            for r1,r2 in itertools.combinations(range(k),2): cl.append([-d[(q,y,r1)],-d[(q,y,r2)]])
    for v in V:
        ys=[y for y in Ys if F.tr.get((v,y))]
        for q in range(k):
            cl.append([-p[(v,q)],cv[(q,F.col[v])]])
            for y in ys:
                cl.append([-p[(v,q)]]+[d[(q,y,r)] for r in range(k)])
                for r in range(k):
                    for v2 in F.tr[(v,y)]: cl.append([-p[(v,q)],-d[(q,y,r)],p[(v2,r)]])
    for v in F.init: cl.append([p[(v,0)]])
    if K:
        assert len(K)==k
        # symmetry breaking: K[i] -> state i; K must include eps first
        Ks=sorted(K,key=len)
        assert Ks[0]==()
        for i,w in enumerate(Ks):
            for v in F.run(w): cl.append([p[(v,i)]])
    s=Cadical153(bootstrap_with=cl)
    r=s.solve(); s.delete(); return r

def rand_hct(l,T,nR,dens,pbad,rng):
    R=list(range(nR)); A={(r,a):rng.choice(R) for r in R for a in (0,1)}
    Forb=set()
    for t in range(T):
        for r in R:
            for s_ in range(T):
                for r2 in R:
                    for k in range(1,l+1):
                        if rng.random()<dens: Forb.add((t,r,s_,r2,k))
    Bad={(t,r) for t in range(T) for r in R if rng.random()<pbad}
    return A,0,Forb,Bad

def typ(A,r0,g):
    r=r0
    for a in g: r=A[(r,a)]
    return r

def hct_solve(l,T,A,r0,Forb,Bad):
    G=list(itertools.product((0,1),repeat=l))
    for tt in itertools.product(range(T),repeat=len(G)):
        t=dict(zip(G,tt)); ok=True
        for g in G:
            if (t[g],typ(A,r0,g)) in Bad: ok=False;break
            for k in range(1,l+1):
                h=list(g); h[k-1]^=1; h=tuple(h)
                if (t[g],typ(A,r0,g),t[h],typ(A,r0,h),k) in Forb: ok=False;break
            if not ok: break
        if ok: return t
    return None

def family_check(F,l,T,A,r0,t):
    # construct W family of (<=) direction and check Lemma 2.3 conditions directly
    G=list(itertools.product((0,1),repeat=l)); R=None
    fl=lambda g,k: tuple(b^(1 if i==k-1 else 0) for i,b in enumerate(g))
    fam=[]
    for j in range(l):
        for p in itertools.product((0,1),repeat=j): fam.append(F.run(p))
    for g in G:
        W=set(F.run(g))|set(F.run((('D',t[g]),)+g))
        for k in range(1,l+1):
            W|=set(F.run(fl(g,k)+(('f',k),)))
            h=fl(g,k); W.add(('tag',t[h],typ(A,r0,h),k))
        fam.append(frozenset(W))
    for io in range(T-1):
        for j in range(l):
            for p in itertools.product((0,1),repeat=j): fam.append(F.run((('J',io),)+p))
    for g in G:
        others=[x for x in range(T) if x!=t[g]]
        for io in range(T-1):
            fam.append(frozenset(F.run((('J',io),)+g)|F.run((('D',others[io]),)+g)))
    for tt in range(T):
        for j in range(l):
            for p in itertools.product((0,1),repeat=j): fam.append(F.run((('D',tt),)+p))
    fam.append(frozenset({'u'}|{v for v in F.col if isinstance(v,tuple) and v[0]=='tag'}))
    for v in F.col:
        if isinstance(F.col[v],tuple) and F.col[v][0]=='sink': fam.append(frozenset({v}))
    # checks
    assert all(len({F.col[v] for v in W})==1 for W in fam), "mono"
    assert any(F.init<=W for W in fam)
    for W in fam:
        for y in F.Y:
            P=F.post(W,y)
            if P and not any(P<=W2 for W2 in fam): return False,len(fam),(W,y,P)
    return True,len(fam),None

if __name__=="__main__":
    mode=sys.argv[1]; seed0=int(sys.argv[2]); n=int(sys.argv[3])
    for seed in range(seed0,seed0+n):
        rng=random.Random(seed*7919+13)
        if mode=='l1': l=1; T=rng.choice([1,2,3]); nR=rng.choice([1,2])
        elif mode=='l2': l=2; T=rng.choice([1,2]); nR=rng.choice([1,2,3])
        else: l=2; T=3; nR=rng.choice([1,2])
        dens=rng.choice([0.1,0.25,0.4,0.6]); pbad=rng.choice([0,0.2,0.4])
        A,r0,Forb,Bad=rand_hct(l,T,nR,dens,pbad,rng)
        F,K,k=build(l,T,A,r0,Forb,Bad)
        assert len(K)==k
        sso=is_sso(F)
        t0=time.time()
        fool=all(conflict(F,F.run(a),F.run(b)) for a,b in itertools.combinations(K,2)) if seed%3==0 else None
        sol=hct_solve(l,T,A,r0,Forb,Bad)
        fc=family_check(F,l,T,A,r0,sol) if sol else None
        satk=sat_sim(F,k,K)
        print(l,T,nR,dens,pbad,seed,len(F.col),k,'SSO',sso,'fool',fool,'HCT',sol is not None,'fam',fc and (fc[0],fc[1]),'SAT@k',satk,'%.1fs'%(time.time()-t0),flush=True)
        if sso is not True or (sol is not None)!=satk or (fc and not fc[0]): print("MISMATCH!!!",flush=True)
