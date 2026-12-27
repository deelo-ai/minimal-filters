"""Independent from-scratch PFDM tools (refuter #2). Filter = (V0, trans, col, Y)
trans: dict (v,y)->frozenset; col: dict v->frozenset. """
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def post(trans, S, y):
    out=set()
    for v in S: out |= trans.get((v,y), frozenset())
    return frozenset(out)

def reach(F):
    V0,trans,col,Y=F
    s0=frozenset(V0); seen={s0}; st=[s0]; E={}
    while st:
        S=st.pop()
        for y in Y:
            T=post(trans,S,y)
            if T:
                E[(S,y)]=T
                if T not in seen: seen.add(T); st.append(T)
    return s0,seen,E

def C(col,S):
    out=set()
    for v in S: out|=col[v]
    return frozenset(out)

def has_sim(F,k):
    """SAT: exists complete deterministic k-state filter output-simulating F."""
    V0,trans,col,Y=F
    s0,R,E=reach(F)
    colours=sorted(set().union(*[col[v] for v in col]),key=str)
    R=list(R); idx={S:i for i,S in enumerate(R)}
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    t={(j,y,jj):nv() for j in range(k) for y in Y for jj in range(k)}
    o={(j,c):nv() for j in range(k) for c in colours}
    r={(i,j):nv() for i in range(len(R)) for j in range(k)}
    cls=[]
    for j in range(k):
        for y in Y:
            lits=[t[(j,y,jj)] for jj in range(k)]; cls.append(lits)
            for a,b in itertools.combinations(lits,2): cls.append([-a,-b])
        lits=[o[(j,c)] for c in colours]; cls.append(lits)
        for a,b in itertools.combinations(lits,2): cls.append([-a,-b])
    cls.append([r[(idx[s0],0)]])
    for S in R:
        i=idx[S]; CS=C(col,S)
        for j in range(k):
            for c in colours:
                if c not in CS: cls.append([-r[(i,j)],-o[(j,c)]])
            for y in Y:
                T=E.get((S,y))
                if T is None: continue
                for jj in range(k):
                    cls.append([-r[(i,j)],-t[(j,y,jj)],r[(idx[T],jj)]])
    s=Cadical153(bootstrap_with=cls); res=s.solve(); s.delete(); return res

def minF(F,kmax=12):
    for k in range(1,kmax+1):
        if has_sim(F,k): return k
    return None

def brute_has_sim(F,k):
    """Exhaustive enumeration of all complete k-state DFAs (tiny instances only),
    checked by explicit product search."""
    V0,trans,col,Y=F
    s0,R,E=reach(F)
    colours=sorted(set().union(*[col[v] for v in col]),key=str)
    Y=list(Y)
    keys=[(j,y) for j in range(k) for y in Y]
    for tr in itertools.product(range(k),repeat=len(keys)):
        d=dict(zip(keys,tr))
        # compute product reachable pairs
        seen={(s0,0)}; st=[(s0,0)]
        while st:
            S,j=st.pop()
            for y in Y:
                T=E.get((S,y))
                if T is None: continue
                p=(T,d[(j,y)])
                if p not in seen: seen.add(p); st.append(p)
        need={}
        ok=True
        for S,j in seen:
            need.setdefault(j,set(colours)); need[j]&=C(col,S)
        if all(need[j] for j in need): return True
    return False
