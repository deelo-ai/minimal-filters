"""Independent check of Theorem G (refuter 2). Own code: own SAT encoding, own subgroup lattice."""
import sys, random, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc

def comp(a,b): return tuple(b[x] for x in a)       # a then b
def gen_group(gens,n):
    e=tuple(range(n)); G={e}; st=[e]
    while st:
        g=st.pop()
        for s in gens:
            h=comp(g,s)
            if h not in G: G.add(h); st.append(h)
    return frozenset(G)
def subgroups(G,n):
    triv=frozenset([tuple(range(n))]); seen={triv}; st=[triv]
    while st:
        H=st.pop()
        for g in G:
            if g not in H:
                J=gen_group(list(H)+[g],n) if len(H)<40 else gen_group(small_gens(H,n)+[g],n)
                if J not in seen: seen.add(J); st.append(J)
    return seen
def small_gens(H,n):
    gs=[]; cur=frozenset([tuple(range(n))])
    for h in sorted(H):
        if h not in cur: gs.append(h); cur=gen_group(gs,n)
    return gs
def info_states(V0,perms):
    s0=frozenset(V0); idx={s0:0}; L=[s0]; tr={}
    i=0
    while i<len(L):
        for z,p in enumerate(perms):
            t=frozenset(p[v] for v in L[i])
            if t not in idx: idx[t]=len(L); L.append(t)
            tr[(i,z)]=idx[t]
        i+=1
    return L,tr
def exact_min(V0,perms,col,kmax):
    L,tr=info_states(V0,perms); nz=len(perms)
    C=[set().union(*[col[v] for v in S]) for S in L]
    allc=sorted(set().union(*C))
    for k in range(1,kmax+1):
        cnt=[0]
        def nv(): cnt[0]+=1; return cnt[0]
        # x[i][q]: some word reaching info i reaches D-state q  (relation, closed under transitions)
        x=[[nv() for q in range(k)] for i in L]
        d={(q,z,p):nv() for q in range(k) for z in range(nz) for p in range(k)}
        o={(q,c):nv() for q in range(k) for c in allc}
        cl=[[x[0][0]]]
        for q in range(k):
            for z in range(nz):
                cl.append([d[(q,z,p)] for p in range(k)])
            cl.append([o[(q,c)] for c in allc])
        for (i,z),j in tr.items():
            for q in range(k):
                for p in range(k):
                    cl.append([-x[i][q],-d[(q,z,p)],x[j][p]])
        for i in range(len(L)):
            for q in range(k):
                # if x[i][q] then the output of q (some chosen colour) must be in C[i]
                for c in allc:
                    if c not in C[i]: cl.append([-x[i][q],-o[(q,c)]])
        with Solver(name='g4',bootstrap_with=cl) as s:
            if s.solve(): return k
    return None
def coherent_min(G,n,V0,col):
    best=None
    for K in subgroups(G,n):
        idx=len(G)//len(K)
        if best is not None and idx>=best: continue
        done=set(); ok=True
        for g in G:
            if g in done: continue
            cos=[comp(h,g) for h in K]; done.update(cos)
            common=None
            for x in cos:
                cs=set().union(*[col[x[v]] for v in V0])
                common=cs if common is None else common&cs
            if not common: ok=False;break
        if ok: best=idx
    return best
def rand_world(rng,mode):
    n=rng.randint(2,6)
    nl=rng.randint(1,3)
    perms=[]
    for _ in range(nl):
        if mode=='dir':
            p=list(range(n)); rng.shuffle(p); p=tuple(p); q=[0]*n
            for i,v in enumerate(p): q[v]=i
            perms+= [p,tuple(q)]
        else:
            p=list(range(n)); vs=list(range(n)); rng.shuffle(vs)
            for i in range(0,n-1,2):
                if rng.random()<0.6: p[vs[i]],p[vs[i+1]]=vs[i+1],vs[i]
            perms.append(tuple(p))
    nc=rng.randint(2,4)
    col=[frozenset(rng.sample(range(nc),rng.choice([1,1,2,2,3]) if nc>=3 else 1)) for _ in range(n)]
    V0=rng.sample(range(n),rng.randint(1,n))
    return n,perms,col,V0
seed,N,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
rng=random.Random(seed); mism=0; tested=0; hist={}
for it in range(N):
    n,perms,col,V0=rand_world(rng,mode)
    G=gen_group(perms,n)
    if len(G)>130: continue
    cm=coherent_min(G,n,V0,col)
    em=exact_min(V0,perms,col,cm+1)
    tested+=1; hist[em]=hist.get(em,0)+1
    if cm!=em:
        mism+=1; print('MISMATCH',n,perms,col,V0,'coherent',cm,'exact',em,flush=True)
print('seed',seed,'mode',mode,'tested',tested,'mismatch',mism,'hist',dict(sorted(hist.items())))
