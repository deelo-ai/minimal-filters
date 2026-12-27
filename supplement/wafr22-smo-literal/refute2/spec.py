"""Independent (refuter #2) construction of the SPECIFICATION (L(F), C(F,.)) of the
claimed reduction, built directly from the table in SSO_NEXP.md s2.1, as a deterministic
partial automaton.  Plus: brute-force tilings, compatibility, own SAT encoding."""
import itertools
from collections import deque

DIRS = ('h','v')

class Tiling:
    def __init__(s, T, H, Vr, t0, n):
        s.T=list(T); s.R={'h':set(H),'v':set(Vr)}; s.t0=t0; s.n=n; s.N=2*n
    def inc(s, x, d):
        n=s.n
        col=int(''.join(map(str,x[:n])),2); row=int(''.join(map(str,x[n:])),2)
        if d=='h':
            if col==2**n-1: return None
            col+=1
        else:
            if row==2**n-1: return None
            row+=1
        return tuple(int(c) for c in format(col,'0%db'%n))+tuple(int(c) for c in format(row,'0%db'%n))
    def pred(s,x,d):
        for y in itertools.product((0,1),repeat=s.N):
            if s.inc(y,d)==x: return y
        return None
    def ent(s):
        return [('th',t) for t in s.T]+[('la',d,a) for d in DIRS for a in s.T]+\
               [('ka',d,b) for d in DIRS for b in s.T]+[('OL',d) for d in DIRS]+[('OS',d) for d in DIRS]
    def symbols(s):
        Y=['0','1']+[('s',r) for r in range(1,s.N+1)]+s.ent()+['nat']+[('mu',d) for d in DIRS]
        Y+=[('pi',d,b) for d in DIRS for b in s.T]+['inv','?','rho']
        return Y
    def tileable(s):
        cells=list(itertools.product((0,1),repeat=s.N))
        # backtracking in row-major order of (row,col)
        n=s.n; G=2**n
        def cell(i,j): return tuple(int(c) for c in format(i,'0%db'%n))+tuple(int(c) for c in format(j,'0%db'%n))
        order=[(i,j) for j in range(G) for i in range(G)]
        tau={}
        def bt(k):
            if k==len(order): return True
            i,j=order[k]
            for t in s.T:
                if (i,j)==(0,0) and t!=s.t0: continue
                if i>0 and (tau[(i-1,j)],t) not in s.R['h']: continue
                if j>0 and (tau[(i,j-1)],t) not in s.R['v']: continue
                tau[(i,j)]=t
                if bt(k+1): return True
                del tau[(i,j)]
            return False
        return bt(0)

def typ(I, kind, args):
    if kind=='R5':
        x2,d,a=args; return ('la',d,a)
    if kind=='R6':
        x,d,a,b=args; return ('ka',d,b) if (a,b) not in I.R[d] else ('OL',d)
    if kind=='R7':
        x,d,c,b=args; return ('ka',d,b) if c==b else ('OS',d)

def build_spec(I):
    """returns start, trans dict state->{sym:state}, out dict state->colour"""
    N=I.N
    trans={}; out={}
    def add(st,y,t): trans.setdefault(st,{})[y]=t
    def sink(c):
        st=('sink',c); out[st]=c; trans.setdefault(st,{}); return st
    def cellans(st,x):
        for r in range(1,N+1): add(st,('s',r),sink(('b',x[r-1])))
    for j in range(N+1):
        for p in itertools.product((0,1),repeat=j):
            st=('P',p); out[st]=('d',j); trans.setdefault(st,{})
            if j<N:
                for a in (0,1): add(st,str(a),('P',p+(a,)))
            for r in range(1,j+1): add(st,('s',r),sink(('b',p[r-1])))
    for x in itertools.product((0,1),repeat=N):
        px=('P',x)
        for Z in I.ent():
            e=('E',x,Z); add(px,Z,e); out[e]='e'; trans.setdefault(e,{})
            cellans(e,x); add(e,'?',sink(('eta',Z))); add(e,'rho',sink('w1' if Z[0]=='th' else 'w0'))
            if Z[0]=='th':
                a=Z[1]
                for d in DIRS:
                    x2=I.inc(x,d)
                    if x2 is not None:
                        r5=('R5',x2,d,a); add(e,('mu',d),r5)
                    for b in I.T:
                        add(e,('pi',d,b),('R7',x,d,a,b))
            if Z[0]=='la':
                d,a=Z[1],Z[2]
                for b in I.T: add(e,('pi',d,b),('R6',x,d,a,b))
        a1=('A1',x); add(px,'nat',a1); out[a1]='e'; cellans(a1,x); add(a1,'rho',sink('w1'))
        if all(v==0 for v in x): add(a1,'?',sink(('eta',('th',I.t0))))
        for d in DIRS:
            x2=I.inc(x,d)
            if x2 is not None:
                a2=('A2',x2,d); add(a1,('mu',d),a2); out[a2]='e'; cellans(a2,x2)
                for b in I.T:
                    a3=('A3L',x2,d,b); add(a2,('pi',d,b),a3); out[a3]='e'; cellans(a3,x2); add(a3,'inv',sink('bL'))
            for b in I.T:
                a3=('A3S',x,d,b); add(a1,('pi',d,b),a3); out[a3]='e'; cellans(a3,x); add(a3,'inv',sink('bS'))
    # R rows
    for st in list(trans.keys()):
        for y,t in list(trans[st].items()):
            if t[0] in ('R5','R6','R7') and t not in out:
                out[t]='e'; trans.setdefault(t,{})
                cx=t[1]; cellans(t,cx)
                Z=typ(I,t[0],t[1:])
                add(t,'?',sink(('eta',Z))); add(t,'rho',sink('w1' if Z[0]=='th' else 'w0'))
    return ('P',()), trans, out

def reachable(start,trans):
    seen={start}; dq=deque([start])
    while dq:
        s=dq.popleft()
        for t in trans[s].values():
            if t not in seen: seen.add(t); dq.append(t)
    return seen

def compatible(trans,out,a,b):
    seen={(a,b)}; dq=deque([(a,b)])
    while dq:
        p,q=dq.popleft()
        if out[p]!=out[q]: return False
        for y,p2 in trans[p].items():
            if y in trans[q]:
                pr=(p2,trans[q][y])
                if pr not in seen: seen.add(pr); dq.append(pr)
    return True

def sat_min(start,trans,out,k,solver='cd15',extra_sym=True,sym=None):
    """exact: exists deterministic partial DFA with <=k states, defined on all of L, output = out."""
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    S=sorted(reachable(start,trans),key=str); idx={s:i for i,s in enumerate(S)}
    Ys=sorted({y for s in S for y in trans[s]},key=str); yi={y:i for i,y in enumerate(Ys)}
    cols=sorted({out[s] for s in S},key=str); ci={c:i for i,c in enumerate(cols)}
    top=[0]
    def nv(): top[0]+=1; return top[0]
    m={(i,q):nv() for i in range(len(S)) for q in range(k)}
    o={(q,c):nv() for q in range(k) for c in range(len(cols))}
    t={}
    cl=[[m[(idx[start],0)]]] if sym is None else [[m[(idx[sk],q)]] for q,sk in enumerate(sym) if q<k]
    for q in range(k):
        # exactly one output
        cl.append([o[(q,c)] for c in range(len(cols))])
        for c1 in range(len(cols)):
            for c2 in range(c1+1,len(cols)): cl.append([-o[(q,c1)],-o[(q,c2)]])
    def tv(q,y,q2):
        if (q,y,q2) not in t: t[(q,y,q2)]=nv()
        return t[(q,y,q2)]
    for q in range(k):
        for y in range(len(Ys)):
            lits=[tv(q,y,q2) for q2 in range(k)]
            enc=CardEnc.atmost(lits,1,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); cl+=enc.clauses
    for s in S:
        i=idx[s]
        for q in range(k):
            cl.append([-m[(i,q)],o[(q,ci[out[s]])]])
            for y,s2 in trans[s].items():
                j=idx[s2]; Y=yi[y]
                cl.append([-m[(i,q)]]+[tv(q,Y,q2) for q2 in range(k)])
                for q2 in range(k):
                    cl.append([-m[(i,q)],-tv(q,Y,q2),m[(j,q2)]])
    with Solver(name=solver,bootstrap_with=cl) as sv:
        r=sv.solve()
    return r,(top[0],len(cl))

def sat_min_stream(start,trans,out,k,sym=None,allowed=None,solver='cd15'):
    """same exact encoding as sat_min, clauses streamed into the solver; optional
    allowed: dict spec-state -> list of permitted simulator states (justified externally),
    and t-variables only created on demand; AMO per (q,y) over the created vars."""
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    S=sorted(reachable(start,trans),key=str); idx={s:i for i,s in enumerate(S)}
    cols=sorted({out[s] for s in S},key=str); ci={c:i for i,c in enumerate(cols)}
    sv=Solver(name=solver); top=[0]
    def nv(): top[0]+=1; return top[0]
    A={s:(range(k) if allowed is None else allowed[s]) for s in S}
    m={(idx[s],q):nv() for s in S for q in A[s]}
    o={(q,c):nv() for q in range(k) for c in range(len(cols))}
    t={}
    def tv(q,y,q2):
        if (q,y,q2) not in t: t[(q,y,q2)]=nv()
        return t[(q,y,q2)]
    if sym is None: sv.add_clause([m[(idx[start],0)]])
    else:
        for q,sk in enumerate(sym):
            if q<k: sv.add_clause([m[(idx[sk],q)]])
    for q in range(k):
        sv.add_clause([o[(q,c)] for c in range(len(cols))])
        for c1 in range(len(cols)):
            for c2 in range(c1+1,len(cols)): sv.add_clause([-o[(q,c1)],-o[(q,c2)]])
    for s in S:
        i=idx[s]
        for q in A[s]:
            sv.add_clause([-m[(i,q)],o[(q,ci[out[s]])]])
            for y,s2 in trans[s].items():
                j=idx[s2]
                # q must have a y-successor among states allowed for s2 (others are forbidden)
                sv.add_clause([-m[(i,q)]]+[tv(q,y,q2) for q2 in A[s2]])
                for q2 in A[s2]:
                    sv.add_clause([-m[(i,q)],-tv(q,y,q2),m[(j,q2)]])
    # determinism: AMO over all created t(q,y,.)  (a t(q,y,q2) with q2 not allowed for some
    # successor is simply never created, i.e. false -- sound because then m[(j,q2)] would be false)
    groups={}
    for (q,y,q2),v in t.items(): groups.setdefault((q,y),[]).append(v)
    for lits in groups.values():
        if len(lits)>1:
            enc=CardEnc.atmost(lits,1,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv)
            for c in enc.clauses: sv.add_clause(c)
    r=sv.solve(); sv.delete()
    return r,(top[0],len(t))
