# Independent check of Theorem G (own code): min simulator size (SAT, own encoding) vs min index coherent subgroup.
import sys, random, itertools
from pysat.solvers import Solver
def compose(a,b): return tuple(b[a[i]] for i in range(len(a)))  # apply a then b
def gen_group(gens,n):
    e=tuple(range(n)); G={e}; fr=[e]
    while fr:
        x=fr.pop(); 
        for g in gens:
            y=compose(x,g)
            if y not in G: G.add(y); fr.append(y)
    return G
def closure(S,n): return frozenset(gen_group(list(S),n)) if S else frozenset([tuple(range(n))])
def all_subgroups(G,n):
    e=tuple(range(n)); start=frozenset([e]); seen={start}; fr=[start]
    while fr:
        H=fr.pop()
        for g in G:
            if g in H: continue
            K=closure(set(H)|{g},n)
            if K not in seen: seen.add(K); fr.append(K)
    return seen
def img(S,g): return frozenset(g[v] for v in S)
def C(S,col):
    o=set()
    for v in S: o|=col[v]
    return o
def coherent_min(G,K_list,V0,col,n):
    best=None
    for K in K_list:
        idx=len(G)//len(K)
        if best is not None and idx>=best: continue
        ok=True
        for g in G:
            common=None
            for h in K:
                c=C(img(V0,compose(h,g)),col)
                common=c if common is None else common&c
                if not common: break
            if not common: ok=False;break
        if ok: best=idx
    return best
def info(V0,perms):
    s=frozenset(V0); st=[s]; idx={s:0}; tr={}
    k=0
    while k<len(st):
        for z,p in enumerate(perms):
            t=img(st[k],p)
            if t not in idx: idx[t]=len(st); st.append(t)
            tr[(k,z)]=idx[t]
        k+=1
    return st,tr
def sat_min(st,tr,nz,col,kmax):
    cols=sorted(set().union(*[C(S,col) for S in st]))
    for k in range(1,kmax+1):
        c=itertools.count(1)
        r={(i,q):next(c) for i in range(len(st)) for q in range(k)}
        t={(q,z,p):next(c) for q in range(k) for z in range(nz) for p in range(k)}
        o={(q,a):next(c) for q in range(k) for a in cols}
        cl=[[r[(0,0)]]]
        for q in range(k):
            for z in range(nz):
                cl.append([t[(q,z,p)] for p in range(k)])
            cl.append([o[(q,a)] for a in cols])
        for i,S in enumerate(st):
            cs=C(S,col)
            for q in range(k):
                for a in cols:
                    if a not in cs: cl.append([-r[(i,q)],-o[(q,a)]])
        for (i,z),j in tr.items():
            for q in range(k):
                for p in range(k):
                    cl.append([-r[(i,q)],-t[(q,z,p)],r[(j,p)]])
        with Solver(name='g3',bootstrap_with=cl) as s:
            if s.solve(): return k
    return None
def rand_world(rng):
    n=rng.randint(2,5); nz=rng.randint(1,3)
    mode=rng.choice(['dir','und'])
    perms=[]
    for _ in range(nz):
        if mode=='dir':
            p=list(range(n)); rng.shuffle(p); perms.append(tuple(p)); 
        else:
            p=list(range(n)); vs=list(range(n)); rng.shuffle(vs)
            for a in range(0,n-1,2):
                if rng.random()<0.7: p[vs[a]],p[vs[a+1]]=vs[a+1],vs[a]
            perms.append(tuple(p))
    if mode=='dir':
        perms=perms+[tuple(sorted(range(n),key=lambda i:p[i])) for p in perms]  # inverses
    ncol=rng.randint(2,3)
    col=[set(rng.sample(range(ncol),rng.randint(1,2 if rng.random()<0.4 else 1))) for _ in range(n)]
    V0=rng.sample(range(n),rng.randint(1,n))
    return n,perms,col,V0,mode
seed,N=int(sys.argv[1]),int(sys.argv[2]); rng=random.Random(seed); bad=0; hist={}
for it in range(N):
    n,perms,col,V0,mode=rand_world(rng)
    G=gen_group(perms,n); subs=all_subgroups(G,n)
    cm=coherent_min(G,subs,frozenset(V0),col,n)
    st,tr=info(V0,perms)
    sm=sat_min(st,tr,len(perms),col,cm+1)
    hist[(cm,sm)]=hist.get((cm,sm),0)+1
    if cm!=sm: bad+=1; print('MISMATCH',n,perms,col,V0,cm,sm)
print('seed',seed,'N',N,'bad',bad,sorted(hist.items()))
