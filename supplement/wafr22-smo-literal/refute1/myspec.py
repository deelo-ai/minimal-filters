"""Independent re-implementation (refuter #1) of the TABLE of SSO_NEXP.md sec 2.1 as a finite
partial map string->output, plus an independent SAT minimum-consistent-DFA encoding.
Symbols use the same naming as tiling_red.py only so we can compare against its filter."""
import itertools, random, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

D = ('h','v')
def spec(T,H,Vr,t0,n):
    N=2*n; R={'h':set(H),'v':set(Vr)}
    def inc(x,d):
        col,row=list(x[:n]),list(x[n:])
        part = col if d=='h' else row
        if all(part): return None
        v=int(''.join(map(str,part)),2)+1
        part=[int(c) for c in format(v,'0%db'%n)]
        return tuple(part+row) if d=='h' else tuple(col+part)
    S={}   # string(tuple) -> output
    def b(x): return tuple(str(c) for c in x)
    for j in range(N+1):
        for p in itertools.product((0,1),repeat=j):
            S[b(p)]=('d',j)
            for r in range(1,j+1): S[b(p)+(('s',r),)]=('b',p[r-1])
    Ent=[('th',t) for t in T]+[('la',d,a) for d in D for a in T]+[('ka',d,a) for d in D for a in T]+[('OL',d) for d in D]+[('OS',d) for d in D]
    rows=[]  # (string, cell, type or None)
    for x in itertools.product((0,1),repeat=N):
        X=b(x)
        for Z in Ent: rows.append((X+(Z,),x,Z))
        for a in T:
            for d in D:
                x2=inc(x,d)
                if x2 is not None: rows.append((X+(('th',a),('mu',d)),x2,('la',d,a)))
        for d in D:
            for a in T:
                for bb in T:
                    rows.append((X+(('la',d,a),('pi',d,bb)),x,('ka',d,bb) if (a,bb) not in R[d] else ('OL',d)))
                    rows.append((X+(('th',a),('pi',d,bb)),x,('ka',d,bb) if a==bb else ('OS',d)))
        rows.append((X+('nat',),x,None))
        for d in D:
            x2=inc(x,d)
            if x2 is not None: rows.append((X+('nat',('mu',d)),x2,None))
            for bb in T:
                rows.append((X+('nat',('pi',d,bb)),x,'A3S'))
                if x2 is not None: rows.append((X+('nat',('mu',d),('pi',d,bb)),x2,'A3L'))
        S[X+('nat','rho')]='w1'
        if all(c==0 for c in x): S[X+('nat','?')]=('eta',('th',t0))
    for w,cell,ty in rows:
        S[w]='e'
        for r in range(1,N+1): S[w+(('s',r),)]=('b',cell[r-1])
        if ty=='A3S': S[w+('inv',)]='bS'
        elif ty=='A3L': S[w+('inv',)]='bL'
        elif ty is not None:
            S[w+('?',)]=('eta',ty)
            S[w+('rho',)]='w1' if ty[0]=='th' else 'w0'
    S[()]=('d',0)
    # prefix closure check
    for s in S:
        for i in range(len(s)): assert s[:i] in S, (s,i)
    return S

def residual(S,p):
    L=len(p); return {s[L:]:o for s,o in S.items() if s[:L]==p}
def incompatible(r1,r2):
    for w,o in r1.items():
        if w in r2 and r2[w]!=o: return True
    return False

def fooling_greedy(S, cand):
    res={p:residual(S,p) for p in cand}
    K=[]
    for p in cand:
        if all(incompatible(res[p],res[q]) for q in K): K.append(p)
    return K

def sat_min(S,k,K=None):
    """exists deterministic DFA with k states, output per state, consistent with S (prefix-closed)?
    Symmetry breaking only: K (pairwise incompatible) -> states 0..|K|-1."""
    P=sorted(S,key=len); idx={p:i for i,p in enumerate(P)}
    cols=sorted(set(S.values()),key=str); ci={c:i for i,c in enumerate(cols)}
    pool=IDPool(); X=lambda p,q: pool.id(('x',idx[p],q)); O=lambda q,c: pool.id(('o',q,ci[c]))
    Tv=lambda q,y,q2: pool.id(('t',q,y,q2))
    sol=Cadical153()
    for p in P:
        sol.add_clause([X(p,q) for q in range(k)])
        for q in range(k): sol.add_clause([-X(p,q),O(q,S[p])])
    for q in range(k):
        for c1 in range(len(cols)):
            for c2 in range(c1+1,len(cols)): sol.add_clause([-pool.id(('o',q,c1)),-pool.id(('o',q,c2))])
    ys=set()
    for p in P:
        if p:
            par=p[:-1]; y=p[-1]; ys.add(y)
            for q in range(k):
                for q2 in range(k): sol.add_clause([-X(par,q),-X(p,q2),Tv(q,y,q2)])
    for y in ys:
        for q in range(k):
            for q2 in range(k):
                for q3 in range(q2+1,k): sol.add_clause([-Tv(q,y,q2),-Tv(q,y,q3)])
    if K:
        assert len(K)<=k
        for i,p in enumerate(K): sol.add_clause([X(p,i)])
    r=sol.solve(); sol.delete(); return r

def tileable(T,H,Vr,t0,n):
    N=2*n; m=2**n
    cells=[(i,j) for j in range(m) for i in range(m)]
    for vals in itertools.product(T,repeat=len(cells)):
        tau=dict(zip(cells,vals))
        if tau[(0,0)]!=t0: continue
        if all((i+1>=m or (tau[(i,j)],tau[(i+1,j)]) in H) and (j+1>=m or (tau[(i,j)],tau[(i,j+1)]) in Vr) for (i,j) in cells): return True
    return False
