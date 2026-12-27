"""Own exact-min SAT for the Theorem-B world (relation encoding, incremental lower bound start at hT)."""
import sys, random, time
sys.path.insert(0,'..')
from revnexp2 import *
from pysat.solvers import Solver
def infos(W):
    d=W['delta']; L=[frozenset(W['V0'])]; idx={L[0]:0}; tr={}; i=0
    while i<len(L):
        for z in W['letters']:
            t=frozenset(d[z][v] for v in L[i] if v in d[z])
            if not t: continue
            if t not in idx: idx[t]=len(L); L.append(t)
            tr[(i,z)]=idx[t]
        i+=1
    return L,tr
def feasible(W,L,tr,k):
    col=W['col']; C=[set().union(*[col[v] for v in S]) for S in L]; allc=sorted(set().union(*C),key=str)
    zs=W['letters']; c=[0]
    def nv(): c[0]+=1; return c[0]
    x=[[nv() for q in range(k)] for _ in L]
    d={(q,z,p):nv() for q in range(k) for z in zs for p in range(k)}
    o={(q,a):nv() for q in range(k) for a in allc}
    cl=[[x[0][0]]]
    for q in range(k):
        for z in zs: cl.append([d[(q,z,p)] for p in range(k)])
        cl.append([o[(q,a)] for a in allc])
    for (i,z),j in tr.items():
        for q in range(k):
            for p in range(k): cl.append([-x[i][q],-d[(q,z,p)],x[j][p]])
    for i in range(len(L)):
        for q in range(k):
            for a in allc:
                if a not in C[i]: cl.append([-x[i][q],-o[(q,a)]])
    with Solver(name='g4',bootstrap_with=cl) as s: return s.solve()
seed,N,m,n=map(int,sys.argv[1:5]); rng=random.Random(seed); T=2**(n+1)-1
for it in range(N):
    fam=random_family(rng,m,4); M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
    Dt,Do,q0,St=build_D(W,S); L,tr=infos(W)
    lo=h*T  # check lo infeasible (=> min>=hT+1), then find min upward
    t=time.time(); k=lo
    assert not feasible(W,L,tr,k), 'LOWER BOUND BROKEN'
    k=lo+1
    while not feasible(W,L,tr,k): k+=1
    print(fam,'h',h,'hT',h*T,'exact min',k,'|D|',len(St),'P',len(St)-h*T,'infos',len(L),'%.1fs'%(time.time()-t),flush=True)
