# Exact SAT with only valid symmetry breaking: K pairwise incompatible (checked here), |K|=k
# => any k-state simulator is a bijection on K; rename so K_i -> i; then each prefix p can only go to
# states i with p compatible with K_i (determinism + single outputs). No forcing lemma used.
import sys, random, itertools, time
from collections import defaultdict
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from myspec import spec, tileable
def residuals(S):
    # suffix maps for every prefix, built via trie
    res=defaultdict(dict)
    for s,o in S.items():
        for i in range(len(s)+1): res[s[:i]][s[i:]]=o
    return res
def incompat(r1,r2):
    if len(r1)>len(r2): r1,r2=r2,r1
    return any(w in r2 and r2[w]!=o for w,o in r1.items())
def Kset(T,n,S):
    N=2*n; b=lambda x: tuple(str(c) for c in x)
    Ent=[('th',t) for t in T]+[('la',d,a) for d in 'hv' for a in T]+[('ka',d,a) for d in 'hv' for a in T]+[('OL',d) for d in 'hv']+[('OS',d) for d in 'hv']
    K=[b(p) for j in range(N+1) for p in itertools.product((0,1),repeat=j)]
    K+=[b(x)+(Z,) for x in itertools.product((0,1),repeat=N) for Z in Ent]
    z=b((0,)*N); t=T[0]
    K+=[('0',('s',1)),('1',('s',1))]+[z+(Z,'?') for Z in Ent]+[z+(('la','h',t),'rho'),z+(('th',t),'rho'),z+('nat',('mu','h'),('pi','h',t),'inv'),z+('nat',('pi','h',t),'inv')]
    assert all(k in S for k in K)
    return K
def solve(T,H,Vr,t0,n):
    S=spec(T,H,Vr,t0,n); res=residuals(S); K=Kset(T,n,S); k=len(K)
    N=2*n; m=len(T); assert k==(2**(N+1)-1)+2**N*(5*m+4)+(5*m+10)
    # pairwise incompat of K (by colour first for speed)
    for i in range(k):
        for j in range(i+1,k):
            assert incompat(res[K[i]],res[K[j]]), (K[i],K[j])
    dom={p:[i for i,kk in enumerate(K) if not incompat(res[p],res[kk])] for p in S}
    assert all(dom[p] for p in S)
    pool=IDPool(); sol=Cadical153()
    X=lambda p,q: pool.id(('x',p,q)); Tv=lambda q,y,q2: pool.id(('t',q,y,q2))
    for p in S:
        sol.add_clause([X(p,q) for q in dom[p]])
    for i,kk in enumerate(K): sol.add_clause([X(kk,i)])
    ys=defaultdict(set)
    for p in S:
        if p:
            par,y=p[:-1],p[-1]
            for q in dom[par]:
                for q2 in dom[p]: sol.add_clause([-X(par,q),-X(p,q2),Tv(q,y,q2)]); ys[(q,y)].add(q2)
                # if par at q, p must be at a dom state reachable: covered by at-least-one on p
    for (q,y),targets in ys.items():
        tl=sorted(targets)
        for a in range(len(tl)):
            for c in range(a+1,len(tl)): sol.add_clause([-Tv(q,y,tl[a]),-Tv(q,y,tl[c])])
    # outputs: x[p,q] only on compatible q so empty-suffix output agrees with K_q's output: automatically.
    r=sol.solve(); sol.delete(); return r,k
if __name__=='__main__':
    seed,nT,n,reps=map(int,sys.argv[1:5]); random.seed(seed)
    T=list(range(1,nT+1)); pairs=[(a,b) for a in T for b in T]; ag=0
    for r in range(reps):
        p=random.choice([0.5,0.65,0.8,0.9])
        H={q for q in pairs if random.random()<p}; Vr={q for q in pairs if random.random()<p}; t0=random.choice(T)
        t=time.time(); sat,k=solve(T,H,Vr,t0,n); til=tileable(T,H,Vr,t0,n); ag+=(sat==til)
        print(r,"H",sorted(H),"V",sorted(Vr),"t0",t0,"k",k,"tileable",til,"SAT",sat,"agree",sat==til,"%.1fs"%(time.time()-t),flush=True)
    print("agree",ag,"/",reps)
