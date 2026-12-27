# Independent from-scratch PFDM tools (refuter #3).
import itertools
from pysat.solvers import Minisat22
class Filt:
    def __init__(s, V0, tr, col, Y=None):
        # tr: dict (v,y)->set of v'; col: dict v->frozenset
        s.V0=frozenset(V0); s.tr={}
        for (v,y),T in tr.items(): s.tr[(v,y)]=frozenset(T)
        s.col={v:frozenset(c) for v,c in col.items()}
        s.Y=sorted(set(y for (_,y) in s.tr)|set(Y or []),key=str)
    def post(s,S,y):
        out=set()
        for v in S: out|=s.tr.get((v,y),frozenset())
        return frozenset(out)
    def C(s,S):
        o=set()
        for v in S: o|=s.col[v]
        return frozenset(o)
    def reach(s):
        R={s.V0}; st=[s.V0]; E={}
        while st:
            S=st.pop()
            for y in s.Y:
                P=s.post(S,y)
                if P:
                    E[(S,y)]=P
                    if P not in R: R.add(P); st.append(P)
        return R,E
    def colours(s):
        o=set()
        for c in s.col.values(): o|=c
        return sorted(o,key=str)

def sat_le(F,k):
    R,E=F.reach(); R=list(R); idx={S:i for i,S in enumerate(R)}; cols=F.colours()
    n=[0]
    def nv(): n[0]+=1; return n[0]
    x={(i,j):nv() for i in range(len(R)) for j in range(k)}
    t={(j,y,j2):nv() for j in range(k) for y in F.Y for j2 in range(k)}
    o={(j,c):nv() for j in range(k) for c in cols}
    cl=[[x[(idx[F.V0],0)]]]
    for j in range(k):
        cl.append([o[(j,c)] for c in cols])
        for y in F.Y: cl.append([t[(j,y,j2)] for j2 in range(k)])
            # at-most-one not needed: any choice yields a sim (pick one) since constraints are implications
    for (S,y),P in E.items():
        for j in range(k):
            for j2 in range(k):
                cl.append([-x[(idx[S],j)],-t[(j,y,j2)],x[(idx[P],j2)]])
    for S in R:
        CS=F.C(S)
        for j in range(k):
            for c in cols:
                if c not in CS: cl.append([-x[(idx[S],j)],-o[(j,c)]])
    with Minisat22(bootstrap_with=cl) as s: return s.solve()
# Note on at-most-one omission: if a model sets several t(j,y,*), choose any one; the x-closure of the chosen
# DFA is contained in the model's x, so all output constraints still hold. Same for colours.

def minsat(F,kmax=12):
    for k in range(1,kmax+1):
        if sat_le(F,k): return k
    return None

def brute_le(F,k):
    """enumerate all complete k-state DFAs (initial 0) with one colour per state; product check"""
    R,E=F.reach(); cols=F.colours(); Y=F.Y
    keys=[(j,y) for j in range(k) for y in Y]
    for delta in itertools.product(range(k),repeat=len(keys)):
        d=dict(zip(keys,delta))
        # product reachability
        seen={(F.V0,0)}; st=[(F.V0,0)]
        while st:
            S,j=st.pop()
            for y in Y:
                P=E.get((S,y))
                if P is not None:
                    p=(P,d[(j,y)])
                    if p not in seen: seen.add(p); st.append(p)
        ok=True; allowed={j:set(cols) for j in range(k)}
        for S,j in seen: allowed[j]&=F.C(S)
        if all(allowed[j] for j in range(k) if any(jj==j for _,jj in seen)): return True
    return False
